# How the encoder works

Lucas Allen and Claude · December 2026 · for `solve_by_sat` 1.0.0

This document explains how `solve_by_sat` turns a goal into one SAT problem. It is written for a reader who has built a
SAT encoding before, but not this one. It explains what is encoded and why, and points to the code. The reference is
`SPEC.md`: every section here names the part of it that gives the details.

It also tells how the design got here. The project started from a design note of November 2026, which this document
calls *the first design*. Section 2 summarises it, so nothing else is needed to follow the rest. Its central idea
survives: a proof is a tree of bounded size, and the SAT solver chooses what each node applies. Its treatment of
unification did not survive. Section 3 says why, with an example, and the rest of the document describes what replaced
it.

## 1. The problem

Given a goal `G`, a list `H` of lemmas and a bound `N`, build one CNF formula that is satisfiable exactly when `G` has a
proof of at most `N` nodes in a fixed class (SPEC 1 and 2). A satisfying assignment is turned back into a Lean term,
and Lean's kernel checks it.

The class is **backward chaining**. A node of the proof:

1. introduces the binders of its goal (`intro`);
2. applies one clause whose conclusion equals the goal after substituting terms for the clause's variables (`apply`,
   `exact`): a lemma of `H`, a hypothesis in scope, or a built-in rule such as `And.intro`;
3. proves each premise of that clause in a child node.

The size of a proof is its number of nodes. Arguments that unification determines cost nothing, as `_` does in Lean.
The statements allowed are first-order hereditary Harrop formulas: `∀`, `→`, `∧`, `∨`, `∃`, `↔` and `True`, with atoms
whose arguments are ordinary terms. Unification is **syntactic**: terms are compared after a fixed preprocessing, and
nothing is unfolded or computed.

The hard part is not the tree. It is that the clauses' variables must take values, and those values must be
consistent across the whole tree. That is a unification problem, and which equations it contains depends on the tree
the solver picks.

## 2. The first design

The first design reduced proof search to SAT with three kinds of variables, for nodes α < β of a tree of at most N
nodes:

| Variable | Meaning |
| --- | --- |
| `x(α, h)` | node α is assigned the potential hypothesis `h` |
| `y(α, β, k)` | node β is the k-th child of node α |
| `z(α, h)` | `h` is in the context of node α |

Its clauses give the tree its shape (one root, one parent each, unused nodes at the end), give each node one
hypothesis with the right number of children, and pass the context down (`z(α, h) ∧ y(α, β, k) ⇒ z(β, h)`).

**Unification was precomputed, pair by pair.** Each lemma's variables were replaced by metavariables once. For every
potential hypothesis `h` and potential goal `g`, the design precomputed whether their types unify, and what that forces
on the non-propositional arguments: the tables `U` ("upper" unification, `h`'s own arguments) and `L` ("lower", the
arguments of the hypothesis that created `g`). A matrix `M` over the list `E` of expressions that occur in these
constraints recorded which pairs unify. Two uses of hypotheses that would force the same argument to two expressions
that do not unify became a binary clause `¬x(α₁, h₁) ∨ ¬x(α₂, h₂)`.

What it got right, and what the encoder still does:

- a proof is a tree of bounded size, and the solver chooses its shape and what each node applies;
- `y(α, β, k)` is kept exactly, with children numbered after their parents, so there are no cycles;
- unused nodes form a suffix;
- the context of a node depends on the path from the root, so it is tracked per node;
- the potential goals and hypotheses form a finite, static structure computed before solving.

## 3. Why unification moved into the SAT problem

### 3.1 Pairwise unifiable is not jointly unifiable

The decisive problem. A proof tree gives a *set* of equations between terms, and the set must have one unifier. A
pairwise check only asks that each pair of terms constrained to the same variable unify. The set can fail even when
every pair succeeds, because a variable shared between two pairs must take one value in both.

An example, which section 12 traces through the encoder:

```lean
example (a b : Nat) (P R : Nat → Prop) (S : Nat → Nat → Prop) (G : Prop)
    (lem : ∀ x y, P x → R y → S x y → G)
    (hp : P (Nat.succ a)) (hr : R b) (hs : ∀ z, S (Nat.succ z) z) : G
```

The only tree that could prove it applies `lem` at the root and `hp`, `hr` and `hs` to its three premises. That tree
gives the equations:

- `x = succ a`, from `hp`;
- `y = b`, from `hr`;
- `x = succ z` and `y = z`, from `hs`.

Pairwise, all is well. The two terms for `x`, `succ a` and `succ z`, unify (with `z = a`). The two terms for `y`, `b`
and `z`, unify (with `z = b`). No pair of hypothesis uses conflicts, so the first design accepts the tree. But jointly,
`z = a` and `z = b`, and `a` and `b` are different variables: the goal has no proof. Change `hr` to `R a`, and it has
one, `lem (Nat.succ a) a hp hr (hs a)`, of 4 nodes.

The conflict passes through `z`, a variable of `hs` that neither pair mentions on its own. In general, deciding whether
a set of equations has a unifier needs transitive reasoning over equalities between subterms. No table of pairs fixed in
advance can express this, because which equations are in the set depends on the tree.

### 3.2 Four more problems

- **One copy of each lemma's variables.** A lemma used twice with different instantiations needs two copies of its
  variables. `x ≤ w` from `x ≤ y`, `y ≤ z`, `z ≤ w` uses `Nat.le_trans` twice, at different arguments.
- **The context.** The first design's context clauses only forced `z(α, h)` true where it must be. Nothing forced it
  false elsewhere, so a solver could set it true everywhere, and use any hypothesis anywhere.
- **The occurs check and the scope of variables.** A unifier must not make `x = f x`. A witness for an `∃` must not
  mention a variable introduced later, inside the proof of the body (`∃ x, ∀ y, x = y` is not provable). Neither is a
  property of pairs of terms.
- **Undetermined and ill-typed arguments.** A variable that no equation fixes still needs a value, and the value needs
  the right type.

### 3.3 The idea that replaced it

**The SAT problem itself solves the unification.** Every occurrence of a term in the proof is an *object*, a copy of a
template at a node of the tree. Every object carries a *label*, a vector of SAT variables. Equal labels mean equal
terms. Matching a clause's head against a goal says "these labels are equal", under the condition that the node
applies that clause to that goal. The clause families then make the labels behave exactly like terms:

- labels of different head symbols differ;
- equal labels with the same head symbol have equal children (decomposition);
- a term's rank is above its children's (the occurs check);
- each label records which nodes' eigenvariables the term contains (scope);
- every variable equals some actual term (groundness).

This is the union-find of a unification algorithm, stated declaratively: a label names an equivalence class.
Equality of bit vectors is transitive by construction, so the joint reasoning of 3.1 comes for free. The solver chooses
the tree and the classes together. Each node has its own copies of the templates, which answers the first problem of
3.2.

The price is size. Decomposition is quadratic in the number of objects of each symbol, and groundness is quadratic in
the number of variables and candidates. Together they are 85 to 97% of the clauses on real problems (section 8).

## 4. The pipeline

| Stage | What it does | Code | SPEC |
| --- | --- | --- | --- |
| Compile | turn the goal and `H` into a *clause forest* (`MetaM`) | `SolveBySat/Compile.lean`, `Forest.lean`, `Term.lean` | 4 |
| Encode | turn the forest and `N` into a CNF (pure) | `SolveBySat/Encode.lean`, `CNF.lean` | 5, 6 |
| Solve | write DIMACS, run CaDiCaL, read and check the model | `SolveBySat/Solver.lean` | 3 |
| Decode | rebuild the proof term from the model; the kernel checks it | `SolveBySat/Decode.lean` | 8 |

Only the first and last stages use Lean's metaprogramming. The encoder works on plain data, and is tested against a
brute-force prover over forests (`SolveBySat/Reference.lean`) on thousands of random forests.

## 5. Compilation: the clause forest

Compilation turns the problem into a finite, static structure (SPEC 4). It is finite because every piece is a
subformula of the goal or of a statement in `H`. This is the first design's lists of potential goals and potential
hypotheses, made precise.

**Preprocessing first** (SPEC 4.1). The tactic reverts the local context, so the goal is closed. Each type is
normalised: metavariables instantiated, β-reduced, `let` inlined; `Not`, `Ne`, `GE.ge` and `GT.gt` unfolded; universe
levels normalised. Nothing else is unfolded.

**Goal positions.** A goal formula `∀ b₁ … bₘ, R` gives a goal position `g`:

- its non-Prop binders are *eigenvariables*;
- its Prop binders give *local clauses*, usable only below a node that solves `g`;
- its target `R` is an atom.

The root goal is one. So is every premise of every clause.

**Clauses.** A clause formula `∀ a₁ … aₖ, R` gives a clause `c`:

- its non-Prop binders are *clause variables*, fresh at each use;
- its Prop binders are *premises*, each a goal position;
- its head `R` is an atom.

A constant of `H` gives a global clause. A hypothesis gives a clause local to its goal position. A head `A ∧ B` or
`A ↔ B` also gives one clause per projection (`And.left`, `Iff.mp`, …), called *split paths*.

**Opaque atoms and built-in rules.** Every target and every head is an atom in its own right, whatever its connective,
so `h : A ∨ B` proves the goal `A ∨ B`. A target with a connective also gets built-in clauses, local to its goal
position: `And.intro`, `Or.inl` and `Or.inr`, `Exists.intro` with a clause variable for the witness, `Iff.intro` and
`True.intro`.

**Templates** (SPEC 4.5). An atom is a predicate symbol over argument templates. A template is a tree whose leaves are
static variables (eigenvariables and clause variables) or constants. A constant `c` applied to levels and arguments is
the symbol `c:<name>`. An atom whose head is an eigenvariable, such as `P x` for `P : Nat → Prop`, is the symbol `app`
with the variable as its first argument. Lambdas and `∀` inside terms are `lam` and `pi`, with de Bruijn leaves. A
proof inside a term is the single constant `⟨proof⟩`.

**Frames** (SPEC 4.4). Each static variable has a unique name. The variables in scope at a position follow the
forest: a local clause of `g` sees `g`'s eigenvariables and everything `g` sees, and a premise of `c` sees `c`'s
variables and everything `c` sees. A goal position's *goal frame* and a clause's *clause frame* are the variables
their templates may mention.

**Data clauses** (SPEC 4.3). A constant of `H` whose type is not a proposition, such as `Nat.zero` or `Nat.succ`, is a
*data clause*. A clause variable whose type such a constant can build gets an optional *data position*, a child that
builds its value. This is how a witness that no equation determines can be constructed (`∃ n : Nat, n ≤ n` with
`[Nat.le_refl, Nat.zero]`).

## 6. The variables

### 6.1 The tree (SPEC 5.1)

Nodes are numbered 0 to N − 1. Node 0 is the root, and a parent always has a smaller number than its children.

| Variable | Meaning | In the first design |
| --- | --- | --- |
| `act(α)` | node α is used | `x(α, blank)` negated |
| `gp(α, g)` | node α solves goal position `g` | implicit |
| `cl(α, c)` | node α applies clause `c` | `x(α, h)` |
| `y(α, β, k)` | node β is child `k` of node α | the same |
| `anc(γ, β)` | node γ is a proper ancestor of β | none |
| `u(β, γ)` | the local clause applied at β was introduced by node γ | `z(α, h)`, replaced |

Making the goal a node solves explicit (`gp`) lets matching be stated per node. The context variable `z` became
`u(β, γ)`: a use of a local clause names the node that introduced it. That node must solve the clause's goal position,
and must be β itself or an ancestor of β. This replaces "true where it must be" with a witness that can be checked.

### 6.2 Objects (SPEC 5.2)

Each node owns a private copy of every template it may use:

| Object | One per | Active when |
| --- | --- | --- |
| goal slot | node α and static variable `b` of a goal frame | constrained only when used |
| clause slot | node α and static variable `b` of a clause frame | constrained only when used |
| rigid object | node α and non-ground template position below an atom | `gp(α, g)` or `cl(α, c)` for its template |
| value object | node α and data clause `c` | `cl(α, c)` |
| type-template object | node α and the type of a variable or position | with its owner; only when typing needs it |
| ground object | distinct ground subterm, shared by all nodes | always |

Each node has **two frames** of slots, goal and clause. With one frame, a clause applied inside one of its own premises
would share its variables with the instance above it. The goal slots of a child are linked to the clause slots of its
parent (section 7.4), so values flow along the tree.

### 6.3 Labels (SPEC 5.3)

Every object carries a label, a bit vector of fixed width `W`, with these fields:

| Field | Bits | Meaning |
| --- | --- | --- |
| `sym` | log₂(symbols + 1) | the head symbol of the term |
| `idx` | log₂(objects + 1) | separates different terms with the same symbol |
| `rank` | about log₂(N · positions) | the term's height, for the occurs check |
| `esc` | N | the nodes whose eigenvariables occur in the term |
| `open` | 1, if needed | the term has a loose bound variable |

Ground objects have constant labels, each with its own `idx`, so two different constants can never be equal. An
eigenvariable's goal slot has free bits like any slot, but family 7 sets its label to a constant code of (node,
variable) at the node that introduces it, so two different eigenvariables can never be equal either. Rigid objects have
their `sym` and `open` fixed and the rest free. Other slots are free (except `open`, which is 0: a clause variable never
takes an open value). **Two objects denote the same term exactly when their labels are equal.**

Each label is allocated once and reused. Twice during the implementation, a missed cache gave an object fresh bits at
each use, which silently disabled matching; a unit test now checks every kind of object.

## 7. The clause families

The CNF is the conjunction of the families below (SPEC 6). The family names are those of `Encode.lean` (`setFamily`),
and section 12.6 counts the clauses of each. `X ⇒ L(o) = L(o′)` is bitwise equality under condition `X`. The clause
builder folds constant bits: a constant bit against a free one is a unit under `X`, and two constant bits that differ
give the single clause `¬X`.

### 7.1 The tree: families 1 and 2 (SPEC 6.1, 6.2)

- Used nodes form a prefix; node 0 is used and solves the root.
- Each used node solves exactly one position and applies exactly one clause (at-most-one by the ladder encoding for
  six or more literals).
- Each used node after the root has exactly one parent edge; each child index of a node has at most one child.
- Applying `c` at α requires a child for each premise index of `c`, and none at indices `c` does not have. A data index
  may have a child.
- `cl(α, c) ∧ y(α, β, k) ⇒ gp(β, g)`, where `g` is `c`'s premise or data position at index `k`.

### 7.2 Context: family 3 (SPEC 6.3)

- A global clause names no introducer. A clause local to `g` names exactly one, γ ≤ β, with `gp(γ, g)`. A built-in rule
  names its own node.
- `u(β, γ) ⇒ anc(γ, β)` for γ < β, and `anc` is true only along real parent edges. Only this direction is needed.

### 7.3 Matching: family 4 (SPEC 6.4)

For each node α, position `g` and clause `c`:

- if the kinds differ (a proof clause at a data position, or the reverse), or the predicate symbols or arities of
  `tgt(g)` and `head(c)` differ: `¬gp(α, g) ∨ ¬cl(α, c)`;
- otherwise, for each argument `i`: `gp(α, g) ∧ cl(α, c) ⇒ L(argᵢ of tgt(g) at α) = L(argᵢ of head(c) at α)`.

This is the only place a goal meets a clause. Everything else makes labels behave like terms.

### 7.4 Unification: families 5, 6 and 7 (SPEC 6.5 to 6.7)

- **Decomposition (5).** For each pair of objects with the same symbol and arity, not both ground: a variable `sm`
  ("same"), and `d` variables for the bits that could differ, with
  `¬act(o) ∨ ¬act(o′) ∨ d₁ ∨ … ∨ dᵥ ∨ sm` and `sm ⇒ L(childᵢ of o) = L(childᵢ of o′)` for each child. Each `dⱼ`
  implies that bit `j` differs. (The direction matters: defined the other way round, the family constrains nothing.)
  So two active objects with equal labels have equal children: the step of unification that splits `f s = f t` into
  `s = t`. Different symbols need nothing, because their `sym` bits already differ.
- **Links (6).** The parent link: `cl(α, c) ∧ y(α, β, k) ⇒ L(β, goal, b) = L(α, clause, b)` for each variable `b` of
  `c`'s clause frame, so a premise child sees its parent's instance. The introducer link: `u(β, γ) ∧ cl(β, c) ⇒
  L(β, clause, b) = L(γ, goal, b)` for each `b` that a local clause `c` inherits, so a hypothesis used at β has the
  values it had where it was introduced.
- **Eigenvariables, occurs check and scope (7).** A node solving `g` gives each eigenvariable of `g` the constant
  label of (that node, that variable). Every active rigid object ranks above each of its children (a less-than chain
  on the `rank` bits), so no class contains a term and a proper subterm of it. The `esc` bits propagate upwards, and a
  clause variable used at α may not contain an eigenvariable introduced at a later node, or at an earlier node that is
  not its ancestor.

### 7.5 Groundness and typing: family 8 (SPEC 6.8)

A class of slots alone has no head symbol, so it denotes no term. Every clause variable in use must equal some actual
term. For each node α, clause `c`, variable `b` of `c` and *candidate* object `o`, a witness variable `sv` with
`cl(α, c) ⇒` some `sv`, and `sv ⇒ act(o)` and `L(slot) = L(o)`. The candidates are the rigid objects of every node,
the value objects, the ground objects, and the eigenvariable slots of every node. Real proofs use candidates at
descendant and unrelated nodes, so they cannot be restricted to ancestors.

**Typing.** The witness also equates the types: `sv ⇒ L(type of b) = L(type of o)`. When both types are closed, this
is decided at compile time, and the candidate is kept or dropped. Type-template objects are built only when some type
is not closed.

### 7.6 Built arguments (SPEC 6.9)

A data node applies a data clause at a data position. Matching makes the clause's result type equal the variable's
type, and the variable equal the clause's value object. The parent link carries the value back. A value object is
active only when its node applies the clause, so a listed constant cannot be used without spending a node.

### 7.7 Why this is exact (SPEC 6.11)

- A set of first-order equations has a unifier exactly when the terms can be labelled so that equated terms share a
  label, same-label terms with a head symbol have the same symbol and same-label children, and every term with a head
  symbol ranks above its children. Families 4 to 7 say exactly this for the equations of the chosen tree.
- **Completeness:** from a real proof, label each object by its fully instantiated value. Every family is satisfied.
- **Soundness:** from a model, equal labels define the substitution. Groundness gives each class a rigid member, the
  rank order makes the terms finite, and the scope bits keep eigenvariables in scope.
- The kernel's check of the decoded term is a backstop, not part of the argument. It has rejected every false proof
  that a bug ever produced.

## 8. The refinements

Every refinement is exact: it keeps every answer and every least N. Each has an off-switch that gives the earlier CNF
byte for byte (SPEC 6.10).

| Refinement | What it does |
| --- | --- |
| Symmetry breaking | children numbered breadth-first, which rules out other numberings of the same tree |
| Pair pruning | no decomposition for two templates that cannot unify with their variables renamed apart; their `idx` bits are made to differ instead |
| Candidate pruning | no groundness witness for a candidate whose type cannot unify with the variable's |
| Frame pruning | a variable is linked into a child only if it occurs somewhere below it |
| Ladder at-most-one | a sequential encoding for six or more literals |
| **Node–clause bounds** | from the forest alone, a least depth d(g) and a least proof size s(g) for each position. `gp(α, g)` is dead unless d(g) ≤ α and α + s(g) ≤ N, and likewise `cl(α, c)`. Dead literals become unit clauses and constant `false` in the clause builder, so nothing that depends only on them is built. If the root is dead (s(root) > N), the encoder returns one empty clause: the early exit |
| **Exclusive pairs** | no decomposition between two objects of one node whose owners are in one at-most-one group (two clauses at a node, or two positions) |

The first five came in milestone 6. They barely touch the two dominant families. The last two came in milestone 8, and
cut the CNF by 2.5 to 3.4 times at N = 5 on real goals (pooled), and 1.7 to 2.1 times at N = 10 (SPEC 7.5).

**What did not work.** Milestone 8 measured three more reductions and built none (SPEC 7.5):

- typing by static unification would remove 0.75% of the clauses with rewriting rules;
- universe levels as a finite domain exceed 100,000 values on a third of the goals;
- dropping groundness for variables matched by a head is unsound in general: a cycle of variables can leave a class
  with no rigid member.

**Where the size is.** The CNF grows as N³ in the bound and quadratically in the size of `H` (SPEC 7). Groundness and
decomposition are 85 to 97% of the clauses on real goals, before and after milestone 8's reductions. This is the cost of
section 3.3's idea. The natural next step is lazy: solve without most of those clauses, check the model, and add the
ones it violates, as SMT solvers do for congruence. That is planned as a separate project, after 1.0.0.

## 9. Milestone 9: rewriting, cases, induction and classical steps

The first design wanted `rw`, `cases` and `induction`. Each needs a *motive*, which is higher order in general. The
encoder admits them where the motive can be fixed when the clause is made, so the forest stays static and the
encoding stays one shot (SPEC 2.2, 4.7).

- **Rewriting** (`rewrite`, on by default). Substitution and congruence rules, made for the symbols and contexts that
  actually occur in the problem, with `Eq.refl`, `Eq.symm` and `Eq.trans`. Each is an ordinary clause, so families 1 to
  8 cover it. A rewrite at depth d costs about d + 1 nodes. `↔` lemmas also become equations between propositions
  (`iffEq`), proved by `propext`.
- **Case analysis on hypotheses** (`cases`, on by default). An `∨` or `∃` hypothesis gives an *elimination clause*
  with no head, which applies at any proposition position. Its case children *resume* the parent's goal: a new literal
  `r(α, β)` makes β solve the same position with the same values, linked slot by slot, plus the case's hypotheses
  (families 12 and 13).
- **Induction on data** (`induction`, off by default). A rule per candidate binder; its case children *re-enter* the
  goal with the binder set to a constructor term, and induction hypotheses as local clauses (family 14). A literal
  `sb(α, g, b)` marks a slot that holds a substituted term, where no further induction on `b` may apply.
- **Classical steps** (`classical`, off by default). Case splits through clauses `p ∨ ¬p` for the problem's
  propositions, and proof by contradiction, whose hypothesis `¬tgt(g)` resumes `g` (family 15).

Each stage's argument was written and committed before its code, and each was tested against the reference prover,
extended with the stage's rules (SPEC 6.11, 9.2).

## 10. Decoding (SPEC 8)

The decoder replays the tree in Lean:

1. it reads, from the model, each used node's clause, position, children and introducer;
2. at each node it introduces the goal's binders, builds the head term (a constant, a hypothesis, a projection, a
   built-in constructor or a generated rule), and unifies its conclusion with the target;
3. arguments that unification leaves open take the value of their groundness witness: a ground term, an eigenvariable,
   a position of another node's instantiated template, or a built value;
4. the finished term goes to the kernel.

A model that decodes to a term the kernel rejects is a bug, reported as "decoder failed (bug)". The decoder has never
accepted one.

## 11. Around the encoder

The tactic runs the encoder in a loop (M10_PLAN 2). Without `(nodes := N)`, it starts at the least size s(root) from
the node bounds, and tries N = s(root), s(root) + 1, … up to `maxNodes` (10), under a time limit (60 s). The first
satisfiable N gives the proof, minimal if every smaller N was answered UNSAT. With `(nodes := N)`, it builds one CNF
for "at most N nodes". Each CNF is still built once, before its solver runs: the loop is over N, not over the clauses.

`solve_by_sat_export` writes the CNF of one call in DIMACS, with the version, N, the lemmas and the counts as
comments. `solve_by_sat_import` rebuilds the same CNF, checks a solver's assignment against every clause, and decodes
it. So any SAT solver can be used.

## 12. A worked example

This section follows the example of section 3.1 through the encoder. Both versions run with rewriting and case
analysis off, so the forest has only what the statement gives. Everything below was derived by hand from SPEC 4 to 6,
then checked against the encoder's own data; the numbers in 12.6 come from running it. The test suite compiles both
examples (`Test/Encoder.lean`).

```lean
-- provable: x = succ a, y = a, z = a
example (a b : Nat) (P R : Nat → Prop) (S : Nat → Nat → Prop) (G : Prop)
    (lem : ∀ x y, P x → R y → S x y → G)
    (hp : P (Nat.succ a)) (hr : R a) (hs : ∀ z, S (Nat.succ z) z) : G := by
  solve_by_sat (nodes := 4) (rewrite := false) (cases := false)

-- not provable: hr says R b, so z = a and z = b
example (a b : Nat) (P R : Nat → Prop) (S : Nat → Nat → Prop) (G : Prop)
    (lem : ∀ x y, P x → R y → S x y → G)
    (hp : P (Nat.succ a)) (hr : R b) (hs : ∀ z, S (Nat.succ z) z) : G := by
  solve_by_sat (nodes := 4) (rewrite := false) (cases := false)   -- fails
```

### 12.1 The forest

The tactic reverts the context, so the root goal is
`∀ a b P R S G, (∀ x y, P x → R y → S x y → G) → P (succ a) → R a → (∀ z, S (succ z) z) → G`.

| Item | What it is |
| --- | --- |
| `g0`, the root | eigenvariables `a b P R S G`; target `app(G)` |
| `c_lem`, local to `g0` | clause variables `x y : Nat`; premises `g1 g2 g3`; head `app(G)` |
| `c_hp`, local to `g0` | no variables; head `app(P, succ(a))` |
| `c_hr`, local to `g0` | no variables; head `app(R, a)` (`app(R, b)` in the second version) |
| `c_hs`, local to `g0` | clause variable `z : Nat`; head `app(S, succ(z), z)` |
| `g1`, `g2`, `g3` | premises of `c_lem`, no binders; targets `app(P, x)`, `app(R, y)`, `app(S, x, y)` |

So there are 4 positions and 4 clauses. There are no built-in rules (the target `G` has no connective), and no data
positions (nothing in `H` builds a `Nat`). `succ` stands for the symbol `c:Nat.succ`. The predicates are
eigenvariables, so every atom has the symbol `app`, with the predicate as its first argument.

The static test of matching (same symbol and arity) pairs `c_lem` only with `g0` (`app` of arity 1), `c_hs` only with
`g3` (arity 3), and `c_hp` and `c_hr` with both `g1` and `g2` (arity 2). Whether `c_hp` matches `g2` is left to the
labels, because it depends on the first argument: `P` against `R`.

### 12.2 The node bounds

From the forest alone (SPEC 6.10.1):

- least depth: d(g0) = 0, and d(g1) = d(g2) = d(g3) = 1;
- least size: s(g1) = s(g2) = s(g3) = 1 (a hypothesis with no premises), so cs(c_lem) = 1 + 3 = 4 and s(g0) = 4.

At N = 4, the bounds leave:

- `gp(0, g0)`, and `gp(α, gᵢ)` for α = 1 to 3 and i = 1 to 3;
- `cl(0, c_lem)` only (at α ≥ 1, α + 4 > 4);
- `cl(α, c)` for α = 1 to 3 and `c` in `c_hp`, `c_hr`, `c_hs`.

Every other `gp` and `cl` is a dead literal. The N search would start at 4, the least size, and the call without
`(nodes := 4)` behaves the same.

### 12.3 The objects that matter

At node α, writing `o@α` for node α's copy:

- clause slots `x@0` and `y@0` of `c_lem` at the root, and goal slots `x@α`, `y@α` at the children. The parent link
  joins a child's slot to the root's only for the variables that occur at the child's position (frame pruning, section
  8): `x` at `g1`, `y` at `g2`, both at `g3`. The other slots are unconstrained, and their labels mean nothing;
- rigid objects `succ(a)@α` from `c_hp`'s head and `succ(z)@α` from `c_hs`'s head, at nodes 1 to 3: 6 in all;
- clause slots `z@α` of `c_hs`, and the slots of the inherited eigenvariables that occur in the clause applied: `P` and
  `a` for `c_hp`, `R` and `a` (`b` in the second version) for `c_hr`, `S` for `c_hs`, and `G` for `c_lem`. The
  introducer link makes each equal to the root's goal slot, whose label is the constant code of (node 0, that variable).

There are no ground objects (every subterm mentions an eigenvariable), and every type is closed: `Nat` for `a`, `b`,
`x`, `y` and `z`, `Nat → Prop` for `P` and `R`, `Nat → Nat → Prop` for `S`, and `Prop` for `G`. So typing is decided at
compile time, and no type-template object is built. The 6 rigid objects make 15 pairs with the same symbol. 3 of them
are exclusive pairs (`succ(a)@α` and `succ(z)@α` at one node belong to clauses that cannot both be applied there), so 12
pairs get decomposition clauses. Each clause variable has 8 groundness candidates: the 6 rigid objects, and the slots of
`a` and `b` at node 0 (`P`, `R`, `S` and `G` have the wrong type).

### 12.4 The model, in the provable version

| Node | Solves | Applies | Parent edge | Introducer |
| --- | --- | --- | --- | --- |
| 0 | `g0` | `c_lem` | | 0 |
| 1 | `g1` | `c_hp` | `y(0, 1, 0)` | 0 |
| 2 | `g2` | `c_hr` | `y(0, 2, 1)` | 0 |
| 3 | `g3` | `c_hs` | `y(0, 3, 2)` | 0 |

The labels follow:

- **node 1:** matching `app(P, x)` with `app(P, succ(a))` gives `L(x@1) = L(succ(a)@1)`, and the parent link gives
  `L(x@0) = L(x@1)`;
- **node 2:** matching `app(R, y)` with `app(R, a)` gives `L(y@0) = L(a)`, the constant label of (0, `a`);
- **node 3:** matching `app(S, x, y)` with `app(S, succ(z), z)` gives `L(x@3) = L(succ(z)@3)` and `L(y@3) = L(z@3)`;
- **decomposition:** `succ(a)@1` and `succ(z)@3` are active, have the symbol `succ`, and now have equal labels (both
  equal `x`'s), so their children are equal: `L(z@3) = L(a@1) = L(a)`;
- **all consistent:** `x` is `succ a`, and `y` and `z` are `a`;
- **groundness:** `x@0`'s witness is one of the objects with its label, `succ(a)@1` or `succ(z)@3` (the solver chose
  `succ(z)@3`); `y@0` and `z@3` have the eigenvariable slot of `a` at node 0.

The decoder builds `lem (Nat.succ a) a hp hr (hs a)`, and the kernel accepts it. It is minimal, since s(g0) = 4.

### 12.5 Why the second version is unsatisfiable

Only `c_hr` can solve `g2` (`c_hp`'s first argument is `P`, whose label is the constant of (0, `P`), not (0, `R`)). Only
`c_hs` can solve `g3`, and only `c_hp` `g1`. So the tree is forced, and with it the equations:

- node 2 now gives `L(y@0) = L(b)`, the constant of (0, `b`);
- node 3 gives `L(y@3) = L(z@3)`, and the parent link `L(y@3) = L(y@0)`, so `L(z@3) = L(b)`;
- decomposition of `succ(a)@1` and `succ(z)@3`, whose labels both equal `x`'s, gives `L(z@3) = L(a)`.

The constants of (0, `a`) and (0, `b`) have different `idx` bits, so no assignment exists. The pairwise check of the
first design passes here, as section 3.1 showed. The conflict is found through `z`, which only the joint system sees.
The tactic says that no proof with at most 4 nodes exists in the class. Without `(nodes := 4)`, the search answers UNSAT
at every N from 4 to 10.

Leaving out one family at a time shows what the refutation needs. **Without decomposition (family 5), the second version
becomes satisfiable:** nothing then carries the equal labels of the two `succ` objects down to `z`, and the encoder
accepts the tree that the first design accepted. It also becomes satisfiable without the tree, context, matching, link
or eigenvariable families (1 to 4, 6 and 7). It stays unsatisfiable without groundness, symmetry breaking or the node
bounds (8, 10 and 11), which this refutation does not use.

### 12.6 The sizes

Measured on the milestone 10 machine (Intel Core i5-10400), at N = 4:

| | provable | not provable |
| --- | --- | --- |
| answer | SAT | UNSAT |
| variables | 999 | 1,083 |
| clauses | 5,125 | 5,125 |
| time to encode, and to solve (the solver's start included) | 2 ms, 14 ms | 2 ms, 14 ms |

The clauses by family, the same in both versions:

| family | clauses |
| --- | ---: |
| 1 node assignment | 51 |
| 2 tree shape | 130 |
| 3 context (local hypotheses, ancestors) | 84 |
| 4 matching | 946 |
| 5 decomposition | 636 |
| 6 links (environment copies) | 1,960 |
| 7 eigenvariables, occurs check, scope | 183 |
| 8 groundness | 1,105 |
| 10 symmetry breaking | 18 |
| 11 node bounds | 12 |
| total | 5,125 |

On a problem this small, links and matching are the largest families. On real problems, groundness and decomposition
grow fastest and take over (section 8). With N, the clauses grow quickly, in both versions alike: 5,125 at N = 4, then
11,064, 19,018, 31,233, 45,411, 65,809, and 87,798 at N = 10.

## 13. Where to read more

| Topic | SPEC | Code |
| --- | --- | --- |
| the proof class, and what is out of reach | 2 | |
| preprocessing, the forest, templates | 4 | `Compile.lean` (`decompose`, `compileTerm`, `compileAtom`), `Forest.lean` |
| variables, objects and labels | 5 | `Encode.lean` (`Vars`, `Obj`, `Layout`, `lab`) |
| the clause families | 6 | `Encode.lean` (`encodeT`, by family), `CNF.lean` (`eqUnderT`, `ltUnderT`, `amoLadderT`) |
| node bounds | 6.10.1 | `Encode.lean` (`NodeBounds.compute`, `gpLive`, `clLive`) |
| milestone 9's rules | 4.7, 6.12 to 6.14 | `Compile.lean`, `Forest.lean` (`Rules`), `Encode.lean` (families 12 to 15) |
| sizes and measurements | 7 | `eval/` reports |
| decoding | 8 | `Decode.lean` |
| the reference prover and the tests | 9 | `Reference.lean`, `Test/` |
| the first design | 10 | section 2 here |
