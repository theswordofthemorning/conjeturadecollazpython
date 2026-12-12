/-
  Fase 2 «Ratón con Collatz» · 12-12-2026 · contraofensiva contra los rebeldes.
  ARCHIVO GENERADO por certificado.py (profundidad 16): no editar a mano.

  Rebeldes: los N que dejan resto 3 o 7 al dividir por 12, los únicos que
  IgualdadIdentitaria.lean dejó sin gemelo menor explícito. Este archivo copia el
  contenido de IgualdadIdentitaria.lean (para comprobarse suelto) y añade la campaña:
  2296 reglas, cada una válida para una clase infinita de números.
  Resultado: la ley vale para todo N salvo 6815 restos módulo 589824
  (6.933 % de los rebeldes, 1.1554 % de todos los enteros).
  Solo Lean 4 base: se comprueba con `lean Contraofensiva.lean`.
-/

namespace IgualdadIdentitaria

/-- Un paso del mapa clásico. -/
def paso (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- `camino k n`: el número al que llega `n` después de `k` pasos. -/
def camino : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => paso (camino k n)

theorem camino_mas_uno (k n : Nat) : camino (k + 1) n = paso (camino k n) := rfl

theorem paso_par {n : Nat} (h : n % 2 = 0) : paso n = n / 2 := by
  simp [paso, h]

theorem paso_impar {n : Nat} (h : n % 2 = 1) : paso n = 3 * n + 1 := by
  simp [paso, h]

/-- Caminar `a` pasos y luego `b` pasos es caminar `a + b` pasos. -/
theorem camino_suma (a b n : Nat) : camino (a + b) n = camino b (camino a n) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc, camino_mas_uno (a + b) n, ih, camino_mas_uno b (camino a n)]

/-! ## La definición -/

/-- Piso 2. `n` y `m` son identitariamente iguales si sus caminos pasan por un
mismo número, aunque no lleguen al mismo tiempo (`a` y `b` pueden ser distintos). -/
def Identicos (n m : Nat) : Prop :=
  ∃ a b, camino a n = camino b m

/-- Desde el punto de encuentro son el mismo número para siempre: la misma agua. -/
theorem misma_agua {n m a b : Nat} (h : camino a n = camino b m) (j : Nat) :
    camino (a + j) n = camino (b + j) m := by
  rw [camino_suma, camino_suma, h]

/-! ## Es una igualdad de verdad -/

theorem identicos_refl (n : Nat) : Identicos n n := ⟨0, 0, rfl⟩

theorem identicos_symm {n m : Nat} (h : Identicos n m) : Identicos m n := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, a, hab.symm⟩

/-- Si `n` se junta con `m` y `m` con `p`, entonces `n` se junta con `p`: de los dos
puntos de encuentro en el camino de `m`, el que viene después está en los tres caminos. -/
theorem identicos_trans {n m p : Nat} (h1 : Identicos n m) (h2 : Identicos m p) :
    Identicos n p := by
  obtain ⟨a, b, hab⟩ := h1
  obtain ⟨c, d, hcd⟩ := h2
  by_cases hbc : b ≤ c
  · -- el encuentro con `p` viene después
    have hj : c = b + (c - b) := by omega
    refine ⟨a + (c - b), d, ?_⟩
    rw [misma_agua hab (c - b), ← hj, hcd]
  · -- el encuentro con `n` viene después
    have hj : b = c + (b - c) := by omega
    refine ⟨a, d + (b - c), ?_⟩
    rw [hab, ← misma_agua hcd (b - c), ← hj]

/-! ## Ningún efecto de largo plazo puede ser distinto -/

/-- Llegar a 1. -/
def LlegaA1 (n : Nat) : Prop := ∃ t, camino t n = 1

/-- El camino del 1 es el ciclo 1 → 4 → 2 → 1. -/
theorem ciclo_del_uno (k : Nat) : camino k 1 = 1 ∨ camino k 1 = 4 ∨ camino k 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [camino_mas_uno]
    rcases ih with h | h | h <;> rw [h] <;> decide

/-- Llegar a 1 es lo mismo que ser identitariamente igual al 1. -/
theorem llega_a_1_iff (n : Nat) : LlegaA1 n ↔ Identicos n 1 := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, 0, ht⟩
  · rintro ⟨a, b, hab⟩
    have vuelve : ∃ s, camino s (camino b 1) = 1 := by
      rcases ciclo_del_uno b with h | h | h <;> rw [h]
      · exact ⟨0, rfl⟩
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
    obtain ⟨s, hs⟩ := vuelve
    exact ⟨a + s, by rw [camino_suma, hab, hs]⟩

/-- Mismo destino: si son identitariamente iguales, uno llega a 1 si y solo si el otro. -/
theorem mismo_destino {n m : Nat} (h : Identicos n m) : LlegaA1 n ↔ LlegaA1 m := by
  rw [llega_a_1_iff, llega_a_1_iff]
  exact ⟨fun hn => identicos_trans (identicos_symm h) hn,
         fun hm => identicos_trans h hm⟩

/-- Un efecto de largo plazo: una propiedad que no cambia al dar un paso,
porque un número y el siguiente de su camino hacen el mismo viaje. -/
def EfectoDeLargoPlazo (E : Nat → Prop) : Prop :=
  ∀ x, E (paso x) ↔ E x

theorem efecto_en_el_camino {E : Nat → Prop} (hE : EfectoDeLargoPlazo E) (k n : Nat) :
    E (camino k n) ↔ E n := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => rw [camino_mas_uno, hE, ih]

/-- Ningún efecto de largo plazo distingue a dos números identitariamente iguales. -/
theorem ningun_efecto_distinto {n m : Nat} (h : Identicos n m) {E : Nat → Prop}
    (hE : EfectoDeLargoPlazo E) : E n ↔ E m := by
  obtain ⟨a, b, hab⟩ := h
  rw [← efecto_en_el_camino hE a n, hab, efecto_en_el_camino hE b m]

/-- Y al revés: si ningún efecto de largo plazo los distingue, son identitariamente
iguales. «Ningún efecto distinto» y «sus caminos se juntan» dicen lo mismo. -/
theorem identicos_iff_mismos_efectos (n m : Nat) :
    Identicos n m ↔ ∀ E : Nat → Prop, EfectoDeLargoPlazo E → (E n ↔ E m) := by
  constructor
  · intro h E hE
    exact ningun_efecto_distinto h hE
  · intro h
    have hE : EfectoDeLargoPlazo (fun x => Identicos n x) := by
      intro x
      have hpaso : Identicos x (paso x) := ⟨1, 0, rfl⟩
      exact ⟨fun hx => identicos_trans hx (identicos_symm hpaso),
             fun hx => identicos_trans hx hpaso⟩
    exact (h (fun x => Identicos n x) hE).mp (identicos_refl n)

/-! ## El ejemplo del 27 y el 221 -/

set_option maxRecDepth 100000 in
theorem veintisiete_al_9232 : camino 77 27 = 9232 := by decide

set_option maxRecDepth 100000 in
theorem doscientos_veintiuno_al_9232 : camino 80 221 = 9232 := by decide

theorem veintisiete_y_221 : Identicos 27 221 :=
  ⟨77, 80, by rw [veintisiete_al_9232, doscientos_veintiuno_al_9232]⟩

/-- Desde el 9232 van juntos para siempre. -/
theorem veintisiete_y_221_juntos (j : Nat) :
    camino (77 + j) 27 = camino (80 + j) 221 :=
  misma_agua (by rw [veintisiete_al_9232, doscientos_veintiuno_al_9232]) j

/-! ## La ley de Omar y Collatz -/

/-- La ley en una línea: todo número mayor que 1 es identitariamente igual a uno más chico. -/
def LeyDeOmar : Prop :=
  ∀ N, 2 ≤ N → ∃ m, 1 ≤ m ∧ m < N ∧ Identicos N m

/-- Collatz: todo positivo llega a 1. -/
def Collatz : Prop :=
  ∀ N, 1 ≤ N → LlegaA1 N

/-- Fila de dominós: la ley implica Collatz. -/
theorem ley_implica_collatz (h : LeyDeOmar) : Collatz := by
  have hasta : ∀ K N, 1 ≤ N → N ≤ K → LlegaA1 N := by
    intro K
    induction K with
    | zero =>
      intro N h1 h2
      exfalso
      omega
    | succ K ih =>
      intro N h1 h2
      by_cases hN : N = 1
      · subst hN
        exact ⟨0, rfl⟩
      · obtain ⟨m, hm1, hmN, hid⟩ := h N (by omega)
        exact (mismo_destino hid).mpr (ih m hm1 (by omega))
  intro N hN
  exact hasta N N hN (Nat.le_refl N)

theorem collatz_implica_ley (h : Collatz) : LeyDeOmar := by
  intro N hN
  exact ⟨1, Nat.le_refl 1, by omega, (llega_a_1_iff N).mp (h N (by omega))⟩

/-- La ley es exactamente Collatz: ni más fuerte ni más débil. -/
theorem ley_iff_collatz : LeyDeOmar ↔ Collatz :=
  ⟨ley_implica_collatz, collatz_implica_ley⟩

/-! ## Para todo N: dónde la ley ya está demostrada -/

/-- Todo N ≥ 2 que no deja resto 3 ni 7 al dividir por 12 es identitariamente igual
a uno más chico, con el gemelo dado explícitamente:
* si N es par, N/2 (un paso);
* si N = 4q+1, 3q+1 (tres pasos);
* si N = 3r+2, el impar (2N−1)/3, cuyo camino pasa por N en dos pasos. -/
theorem ley_fuera_de_3_y_7 (N : Nat) (h2 : 2 ≤ N) (h3 : N % 12 ≠ 3) (h7 : N % 12 ≠ 7) :
    ∃ m, 1 ≤ m ∧ m < N ∧ Identicos N m := by
  have casos : N % 2 = 0 ∨ N % 4 = 1 ∨ N % 3 = 2 := by omega
  rcases casos with hpar | hcuatro | htres
  · -- par: baja a N/2 en un paso
    exact ⟨N / 2, by omega, by omega, 1, 0, paso_par hpar⟩
  · -- N = 4q+1 con q ≥ 1: baja a 3q+1 en tres pasos
    have e1 : paso N = 3 * N + 1 := paso_impar (by omega)
    have e2 : paso (3 * N + 1) = (3 * N + 1) / 2 := paso_par (by omega)
    have e3 : paso ((3 * N + 1) / 2) = (3 * N + 1) / 2 / 2 := paso_par (by omega)
    have tres : camino 3 N = 3 * (N / 4) + 1 := by
      show paso (paso (paso N)) = 3 * (N / 4) + 1
      rw [e1, e2, e3]
      omega
    exact ⟨3 * (N / 4) + 1, by omega, by omega, 3, 0, tres⟩
  · -- N = 3r+2: el impar (2N−1)/3 pasa por 2N y llega a N
    have i1 : (2 * N - 1) / 3 % 2 = 1 := by omega
    have i2 : 3 * ((2 * N - 1) / 3) + 1 = 2 * N := by omega
    have dos : camino 2 ((2 * N - 1) / 3) = N := by
      show paso (paso ((2 * N - 1) / 3)) = N
      rw [paso_impar i1, i2, paso_par (n := 2 * N) (by omega)]
      omega
    exact ⟨(2 * N - 1) / 3, by omega, by omega, 0, 2, dos.symm⟩

/-- Lo que falta, dicho exacto: Collatz equivale a la ley solo para los N que dejan
resto 3 o 7 al dividir por 12. -/
theorem collatz_iff_ley_en_3_y_7 :
    Collatz ↔ ∀ N, 2 ≤ N → (N % 12 = 3 ∨ N % 12 = 7) →
      ∃ m, 1 ≤ m ∧ m < N ∧ Identicos N m := by
  rw [← ley_iff_collatz]
  constructor
  · intro h N hN _
    exact h N hN
  · intro h N hN
    by_cases h37 : N % 12 = 3 ∨ N % 12 = 7
    · exact h N hN h37
    · exact ley_fuera_de_3_y_7 N hN (fun e => h37 (Or.inl e)) (fun e => h37 (Or.inr e))

/-! # Contraofensiva contra los rebeldes

Una regla conquista una clase entera `N = M t + r` (para todo `t`) con un gemelo
menor `m = α t + β`. Lean no la prueba número a número: camina con formas
lineales, que valen para todos los `t` a la vez. -/

/-- Una forma lineal: el número `a * t + b`, para todo `t`. -/
structure Forma where
  a : Nat
  b : Nat
deriving DecidableEq

def Forma.val (f : Forma) (t : Nat) : Nat := f.a * t + f.b

/-- Un paso del mapa clásico sobre una forma, si su paridad no depende de `t`. -/
def pasoF (f : Forma) : Option Forma :=
  if f.a % 2 = 0 then
    (if f.b % 2 = 0 then some ⟨f.a / 2, f.b / 2⟩ else some ⟨3 * f.a, 3 * f.b + 1⟩)
  else none

theorem pasoF_bien {f g : Forma} (h : pasoF f = some g) (t : Nat) :
    paso (f.val t) = g.val t := by
  obtain ⟨a, b⟩ := f
  simp only [pasoF] at h
  split at h
  · rename_i ha
    obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
    have e : 2 * k * t = 2 * (k * t) := Nat.mul_assoc 2 k t
    have k2 : 2 * k / 2 = k := by omega
    split at h
    · rename_i hb
      cases h
      simp only [Forma.val]
      rw [e, paso_par (by omega), k2]
      omega
    · rename_i hb
      cases h
      simp only [Forma.val]
      rw [e, paso_impar (by omega)]
      have e3 : 3 * (2 * k) * t = 3 * (2 * (k * t)) := by rw [Nat.mul_assoc, e]
      rw [e3]
      omega
  · cases h

/-- `k` pasos sobre una forma, mientras la paridad no dependa de `t`. -/
def caminoF : Nat → Forma → Option Forma
  | 0, f => some f
  | k + 1, f =>
    match caminoF k f with
    | some g => pasoF g
    | none => none

theorem caminoF_bien : ∀ (k : Nat) (f g : Forma), caminoF k f = some g →
    ∀ t, camino k (f.val t) = g.val t
  | 0, f, g, h, t => by
    simp only [caminoF] at h
    cases h
    rfl
  | k + 1, f, g, h, t => by
    simp only [caminoF] at h
    split at h
    · rename_i g' hg'
      show paso (camino k (f.val t)) = g.val t
      rw [caminoF_bien k f g' hg' t]
      exact pasoF_bien h t
    · cases h

/-- Una regla: la clase `M t + r` llega en `pN` pasos a la misma forma a la que
llega `m` en `pM` pasos, y `m` es menor que `M t + r` para todo `t`. -/
def reglaBien (M r pN pM : Nat) (m : Forma) : Bool :=
  match caminoF pN ⟨M, r⟩, caminoF pM m with
  | some g, some h => g == h && decide (m.a ≤ M) && decide (m.b < r) && decide (1 ≤ m.b)
  | _, _ => false

theorem reglaBien_bien {M r pN pM : Nat} {m : Forma} (h : reglaBien M r pN pM m = true)
    (t : Nat) : 1 ≤ m.val t ∧ m.val t < M * t + r ∧ Identicos (M * t + r) (m.val t) := by
  unfold reglaBien at h
  split at h
  · rename_i g g' hg hg'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hgg, ha⟩, hb⟩, h1⟩ := h
    subst hgg
    refine ⟨?_, ?_, ?_⟩
    · simp only [Forma.val]
      omega
    · simp only [Forma.val]
      have := Nat.mul_le_mul_right t ha
      omega
    · refine ⟨pN, pM, ?_⟩
      have h1 := caminoF_bien pN ⟨M, r⟩ g hg t
      have h2 := caminoF_bien pM m g hg' t
      simp only [Forma.val] at h1 h2 ⊢
      rw [h1, h2]
  · cases h

/-- El árbol de la campaña: cada clase queda abierta, conquistada por una regla,
o partida en sus dos mitades (el módulo se duplica). -/
inductive Arbol where
  | abierta : Arbol
  | regla : Nat → Nat → Forma → Arbol
  | partir : Arbol → Arbol → Arbol

def cubre : Nat → Nat → Arbol → Bool
  | _, _, .abierta => true
  | M, r, .regla pN pM m => reglaBien M r pN pM m
  | M, r, .partir i d => cubre (2 * M) r i && cubre (2 * M) (r + M) d

def abiertas : Nat → Nat → Arbol → List (Nat × Nat)
  | M, r, .abierta => [(M, r)]
  | _, _, .regla _ _ _ => []
  | M, r, .partir i d => abiertas (2 * M) r i ++ abiertas (2 * M) (r + M) d

/-- Si el árbol está bien, cada `M t + r` cae en una clase abierta o tiene gemelo menor. -/
theorem cubre_bien : ∀ (A : Arbol) (M r : Nat), cubre M r A = true → ∀ t,
    (∃ p ∈ abiertas M r A, ∃ s, M * t + r = p.1 * s + p.2) ∨
    (∃ m, 1 ≤ m ∧ m < M * t + r ∧ Identicos (M * t + r) m)
  | .abierta, M, r, _, t => Or.inl ⟨(M, r), by simp [abiertas], t, rfl⟩
  | .regla pN pM m, M, r, h, t => Or.inr ⟨m.val t, reglaBien_bien h t⟩
  | .partir i d, M, r, h, t => by
    simp only [cubre, Bool.and_eq_true] at h
    obtain ⟨hi, hd⟩ := h
    have e : ∀ s, M * (2 * s) = 2 * M * s := fun s => by
      rw [Nat.mul_left_comm, Nat.mul_assoc]
    obtain ⟨s, hs⟩ : ∃ s, t = 2 * s ∨ t = 2 * s + 1 := ⟨t / 2, by omega⟩
    rcases hs with rfl | rfl
    · rw [e s]
      rcases cubre_bien i (2 * M) r hi s with ⟨p, hp, s', hs'⟩ | hm
      · exact Or.inl ⟨p, by simp only [abiertas, List.mem_append]; exact Or.inl hp, s', hs'⟩
      · exact Or.inr hm
    · have e2 : M * (2 * s + 1) + r = 2 * M * s + (r + M) := by
        rw [Nat.mul_add, Nat.mul_one, e s]
        omega
      rw [e2]
      rcases cubre_bien d (2 * M) (r + M) hd s with ⟨p, hp, s', hs'⟩ | hm
      · exact Or.inl ⟨p, by simp only [abiertas, List.mem_append]; exact Or.inr hp, s', hs'⟩
      · exact Or.inr hm

/-! ## El certificado: un árbol por cada rebelde módulo 36 -/

/-- Módulo del nivel final. -/
abbrev MF : Nat := 589824

def arbol3 : Arbol :=
  (.partir (.partir (.regla 6 0 ⟨81, 2⟩)
  (.partir (.regla 8 0 ⟨243, 64⟩)
  (.partir (.partir (.partir (.regla 13 0 ⟨2187, 209⟩)
  (.partir (.partir (.regla 16 0 ⟨6561, 977⟩)
  (.partir (.partir (.partir (.regla 21 0 ⟨59049, 4790⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 25736⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 437185⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 503615⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 287717⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 78601⟩))
  (.partir (.partir (.regla 25 9 ⟨209952, 43623⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 27 11 ⟨419904, 96111⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.regla 19 0 ⟨19683, 8114⟩)
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 296021⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 64487⟩)
  (.partir (.regla 26 0 ⟨531441, 229591⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 56458⟩)))))
  (.partir (.partir (.regla 18 2 ⟨13122, 2617⟩)
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 210907⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 177692⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 98899⟩)))
  (.partir (.regla 21 0 ⟨59049, 25088⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 327160⟩))
  (.regla 24 0 ⟨177147, 129533⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 393590⟩))
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 206755⟩)
  .abierta)))
  (.regla 22 9 ⟨69984, 42855⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 24 11 ⟨139968, 95343⟩))
  (.partir (.partir (.partir (.regla 28 15 ⟨559872, 60351⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 26 13 ⟨279936, 130335⟩)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 281489⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 73065⟩))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 314704⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.regla 20 7 ⟨34992, 34107⟩))))))
  (.partir (.partir (.partir (.partir (.partir (.regla 21 13 ⟨31104, 671⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 482336⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 27 19 ⟨248832, 132863⟩))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 29 21 ⟨497664, 195071⟩)
  .abierta)))
  (.partir (.regla 25 17 ⟨124416, 39551⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.regla 23 15 ⟨62208, 23999⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 270590⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 14318⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 420058⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 486488⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 519703⟩))))))
  (.regla 19 11 ⟨15552, 12335⟩)))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 202084⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 168869⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 102439⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 156866⟩))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 484412⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 276818⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 68913⟩))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 310033⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 18470⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 426286⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 492716⟩))))
  (.regla 21 0 ⟨59049, 54151⟩))))
  (.regla 17 9 ⟨7776, 6503⟩)))
  (.partir (.regla 15 2 ⟨4374, 1849⟩)
  (.partir (.partir (.regla 18 2 ⟨13122, 3027⟩)
  (.partir (.partir (.regla 21 0 ⟨59049, 10787⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 178211⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 111781⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 163094⟩))))
  (.partir (.partir (.regla 23 2 ⟨118098, 25549⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 493754⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 526969⟩)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 273704⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 16394⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 423172⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 489602⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 522817⟩))))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 282008⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 55145⟩)
  (.partir (.regla 26 0 ⟨531441, 215578⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 44002⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 99325⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 66110⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 117813⟩)))))))))
  (.partir (.partir (.partir (.partir (.regla 16 0 ⟨6561, 362⟩)
  (.partir (.partir (.regla 19 0 ⟨19683, 2732⟩)
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 286939⟩))
  (.regla 24 0 ⟨177147, 102719⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 353369⟩))
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 48385⟩)))
  (.partir (.partir (.partir (.regla 23 2 ⟨118098, 11479⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 345065⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 27 11 ⟨419904, 141423⟩)
  .abierta))
  (.partir (.regla 25 9 ⟨209952, 88935⟩)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 29522⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 63968⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 494533⟩))))
  (.regla 21 0 ⟨59049, 55766⟩)))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 268255⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 31777⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 235040⟩)
  .abierta))))
  (.partir (.regla 21 0 ⟨59049, 17015⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 450938⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 384508⟩))
  (.regla 24 0 ⟨177147, 167765⟩)))))
  (.regla 18 2 ⟨13122, 8563⟩))
  (.partir (.partir (.partir (.partir (.regla 23 2 ⟨118098, 5943⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 338837⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 372052⟩))
  (.partir .abierta
  .abierta))))
  (.regla 20 7 ⟨34992, 24539⟩))
  (.partir (.partir (.partir (.regla 24 11 ⟨139968, 15791⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 26 13 ⟨279936, 190751⟩))
  (.partir (.partir (.regla 28 15 ⟨559872, 120767⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.regla 22 9 ⟨69984, 33287⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 264103⟩)
  .abierta))))))))
  (.regla 13 0 ⟨2187, 1576⟩))
  (.regla 11 0 ⟨729, 686⟩)))))
  (.partir (.partir (.partir (.partir (.partir (.regla 13 0 ⟨2187, 38⟩)
  (.partir (.partir (.partir (.partir (.regla 20 7 ⟨34992, 1131⟩)
  (.partir (.partir (.regla 23 2 ⟨118098, 15717⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 482693⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 515908⟩))))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 407959⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 22 9 ⟨69984, 44871⟩))
  (.partir (.partir (.regla 24 11 ⟨139968, 27375⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 26 13 ⟨279936, 62367⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 28 15 ⟨559872, 272319⟩)
  .abierta))))))
  (.partir (.regla 18 2 ⟨13122, 4129⟩)
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 412111⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 41551⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 378896⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.regla 21 0 ⟨59049, 26789⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 63353⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 86522⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 528364⟩))))))))
  (.partir (.regla 16 0 ⟨6561, 2489⟩)
  (.partir (.partir (.partir (.regla 21 0 ⟨59049, 6491⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 173378⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 106948⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 159872⟩))))
  (.partir (.partir (.regla 23 2 ⟨118098, 21253⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 488921⟩))))
  (.partir (.partir (.partir .abierta
  (.regla 27 11 ⟨419904, 255087⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 202599⟩)))))
  (.partir (.regla 19 0 ⟨19683, 9248⟩)
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 21476⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 430795⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 497225⟩))))
  (.regla 21 0 ⟨59049, 58159⟩)))))))
  (.partir (.partir (.partir (.regla 17 9 ⟨7776, 519⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 403288⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 303643⟩))
  (.regla 24 0 ⟨177147, 113855⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 370073⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 154175⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.regla 23 2 ⟨118098, 11565⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 478022⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 511237⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 162479⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 96049⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 152606⟩)))
  (.regla 21 0 ⟨59049, 55852⟩)))))
  (.partir (.partir (.partir (.regla 21 13 ⟨31104, 2463⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 152099⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 29 21 ⟨497664, 383487⟩)))
  (.partir (.regla 27 19 ⟨248832, 72447⟩)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 25 17 ⟨124416, 103551⟩)))
  (.partir (.regla 23 15 ⟨62208, 25791⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 471794⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 156251⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 89821⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 148454⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 189466⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.regla 19 11 ⟨15552, 14127⟩))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 267314⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 60465⟩))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 300529⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 12134⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 416782⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 483212⟩))))
  (.regla 21 0 ⟨59049, 45703⟩)))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 474908⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 159365⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 92935⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 150530⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 192580⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.regla 18 2 ⟨13122, 4539⟩)
  (.partir (.partir (.regla 21 0 ⟨59049, 12488⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 312985⟩))
  (.regla 24 0 ⟨177147, 120083⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 379415⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 163517⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 86299⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 196732⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.regla 15 2 ⟨4374, 3865⟩))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 465307⟩))))
  (.regla 22 9 ⟨69984, 35303⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 24 11 ⟨139968, 87791⟩))
  (.partir (.partir (.partir .abierta
  (.regla 28 15 ⟨559872, 332735⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 26 13 ⟨279936, 122783⟩)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 8600⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 66693⟩))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 41815⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.regla 20 7 ⟨34992, 26555⟩)))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 469459⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 436244⟩)))
  (.regla 23 2 ⟨118098, 92527⟩)))
  (.partir (.regla 21 0 ⟨59049, 18716⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 54271⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 124754⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 120701⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.regla 18 2 ⟨13122, 10075⟩)))
  (.partir (.regla 16 0 ⟨6561, 1874⟩)
  (.partir (.partir (.regla 19 0 ⟨19683, 3866⟩)
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 23132⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 59708⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 488143⟩))))
  (.regla 21 0 ⟨59049, 50086⟩)))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 14828⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 72229⟩))
  (.partir (.partir (.regla 25 9 ⟨209952, 37959⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 27 11 ⟨419904, 300399⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 20957⟩)
  (.partir (.regla 26 0 ⟨531441, 164296⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 230726⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 57467⟩))))))
  (.regla 13 0 ⟨2187, 1405⟩))
  (.regla 11 0 ⟨729, 572⟩)))
  (.regla 8 0 ⟨243, 155⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 431897⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 149569⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 49924⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 121856⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 116354⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.regla 21 0 ⟨59049, 7471⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 440201⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 373771⟩))
  (.regla 24 0 ⟨177147, 160607⟩))))
  (.partir (.partir (.regla 23 2 ⟨118098, 22233⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 224303⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 257518⟩)
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 269974⟩))
  (.regla 24 0 ⟨177147, 91409⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 336404⟩))
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 33305⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 153721⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 48067⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 120506⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.regla 18 2 ⟨13122, 9921⟩)))
  (.regla 15 2 ⟨4374, 2293⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 250252⟩)
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 109088⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 358201⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 324986⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 111729⟩)))))
  (.partir (.partir (.partir (.regla 21 0 ⟨59049, 4703⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 437087⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 370657⟩))
  (.regla 24 0 ⟨177147, 158531⟩))))
  (.partir (.partir (.regla 23 2 ⟨118098, 19465⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 221189⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 254404⟩)
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 146455⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 46810⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 119780⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 113240⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 428783⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 468226⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 435011⟩)))
  (.regla 23 2 ⟨118098, 91431⟩)))
  (.partir (.regla 21 0 ⟨59049, 17620⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 53038⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 123932⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 119468⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 111164⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 360277⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 327062⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 85181⟩)
  (.partir (.regla 26 0 ⟨531441, 260632⟩)
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 273088⟩))
  (.regla 24 0 ⟨177147, 93485⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 339518⟩))
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 36073⟩))
  (.regla 19 0 ⟨19683, 14207⟩))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 15671⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 54734⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 480682⟩))))
  (.regla 21 0 ⟨59049, 43454⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 27 11 ⟨419904, 130479⟩)
  .abierta))
  (.partir (.regla 25 9 ⟨209952, 77991⟩)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 331214⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 117265⟩))))))))
  (.partir (.regla 13 0 ⟨2187, 653⟩)
  (.partir (.partir (.regla 16 0 ⟨6561, 1310⟩)
  (.partir (.partir (.regla 19 0 ⟨19683, 3443⟩)
  (.partir (.regla 21 0 ⟨59049, 19927⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 454214⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 387784⟩))
  (.regla 24 0 ⟨177147, 169949⟩)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 27 11 ⟨419904, 221103⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 168615⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 445910⟩)))
  (.regla 23 2 ⟨118098, 101119⟩)))
  (.partir (.regla 21 0 ⟨59049, 27308⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 63937⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 131198⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 130367⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.regla 23 2 ⟨118098, 3319⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 335885⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 369100⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 20342⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 57848⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 485353⟩))))
  (.regla 21 0 ⟨59049, 47606⟩)))
  (.regla 18 2 ⟨13122, 9511⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 472897⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 439682⟩)))
  (.regla 23 2 ⟨118098, 95583⟩)))
  (.regla 20 7 ⟨34992, 25803⟩))
  (.partir (.partir (.partir (.partir (.regla 26 13 ⟨279936, 17055⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 28 15 ⟨559872, 227007⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 24 11 ⟨139968, 122031⟩)))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 364948⟩))
  (.partir .abierta
  .abierta)))
  (.regla 22 9 ⟨69984, 69543⟩))))))))
  (.regla 10 2 ⟨486, 337⟩))
  (.partir (.partir (.partir (.partir (.partir (.regla 18 15 ⟨6912, 191⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 236888⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 486001⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 452786⟩)))
  (.regla 23 2 ⟨118098, 107231⟩))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 378052⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 25 4 ⟨236196, 193959⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.regla 20 17 ⟨13824, 8831⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.regla 22 19 ⟨27648, 19199⟩))
  (.partir (.partir (.partir (.partir (.partir (.regla 30 27 ⟨442368, 12287⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 28 25 ⟨221184, 67583⟩)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 26 23 ⟨110592, 39935⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 24 21 ⟨55296, 53759⟩))))))
  (.partir (.regla 16 13 ⟨3456, 1055⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 484963⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 343799⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 28256⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 84165⟩))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 61471⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 140357⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 73927⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 137858⟩)))
  (.regla 21 0 ⟨59049, 36188⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 489115⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 455900⟩)))
  (.regla 23 2 ⟨118098, 109999⟩))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 281521⟩))
  (.regla 24 0 ⟨177147, 99107⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 347951⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 381166⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 132053⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))))))
  (.partir (.regla 14 11 ⟨1728, 623⟩)
  (.partir (.partir (.partir (.partir (.partir (.regla 21 0 ⟨59049, 1589⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 35003⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 67622⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 500014⟩)))))
  (.partir (.partir (.regla 23 2 ⟨118098, 16351⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 350546⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 383761⟩))
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 275812⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 24 0 ⟨177147, 28871⟩)
  (.partir (.regla 26 0 ⟨531441, 176167⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 242597⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 26699⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 238445⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 487558⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 454343⟩)))
  (.regla 23 2 ⟨118098, 108615⟩))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 379609⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 2576⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 402445⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 468875⟩))))
  (.regla 21 0 ⟨59049, 32959⟩))
  (.regla 19 0 ⟨19683, 12131⟩))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 145028⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 78598⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 140972⟩)))
  (.regla 21 0 ⟨59049, 40340⟩))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 27 11 ⟨419904, 232687⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 180199⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 460571⟩)))
  (.regla 23 2 ⟨118098, 114151⟩)))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 240521⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 489634⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 456419⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 389989⟩))
  (.regla 24 0 ⟨177147, 171419⟩)))))
  (.partir (.partir (.regla 21 0 ⟨59049, 14506⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 33023⟩)
  (.partir (.regla 26 0 ⟨531441, 182395⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 248825⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 32927⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 88317⟩))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 66142⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))))))
  (.partir (.partir (.partir (.partir (.partir (.regla 18 2 ⟨13122, 387⟩)
  (.partir (.partir (.regla 21 0 ⟨59049, 7817⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 307730⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 72293⟩)
  (.partir (.regla 26 0 ⟨531441, 241300⟩)
  .abierta))))
  (.partir (.partir (.regla 23 2 ⟨118098, 22579⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 91832⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 125047⟩)
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 403223⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 21250⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 102740⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 87680⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 120895⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 411527⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 345097⟩))
  (.regla 24 0 ⟨177147, 141491⟩)))
  (.regla 21 0 ⟨59049, 41032⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 228844⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 195629⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 114843⟩))))))
  (.regla 15 2 ⟨4374, 2703⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 400109⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 18136⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 100664⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 84566⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 117781⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 408413⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 341983⟩))
  (.regla 24 0 ⟨177147, 139415⟩)))
  (.regla 21 0 ⟨59049, 38264⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 225730⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 192515⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 112075⟩)))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 221578⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 80414⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 296312⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 86241⟩))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 329527⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 27 11 ⟨419904, 107823⟩)
  .abierta))
  (.partir (.regla 25 9 ⟨209952, 55335⟩)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 302540⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 91777⟩)))
  (.partir (.regla 21 0 ⟨59049, 17966⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 35618⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 452008⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 518438⟩))))))
  (.partir (.partir (.regla 21 0 ⟨59049, 10585⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 310844⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 74369⟩)
  (.partir (.regla 26 0 ⟨531441, 244414⟩)
  .abierta))))
  (.regla 19 0 ⟨19683, 16898⟩)))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 406337⟩)))
  (.regla 23 2 ⟨118098, 65943⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 439552⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 24364⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 104816⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 90794⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 51181⟩)))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 82490⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 298388⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 66065⟩)
  (.partir (.regla 26 0 ⟨531441, 231958⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 331603⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))))
  (.regla 12 9 ⟨864, 839⟩))))))

theorem cubre3 : cubre 36 3 arbol3 = true := by decide +kernel

theorem modulos3 :
    (abiertas 36 3 arbol3).all (fun q => q.1 == MF && decide (q.2 < MF)) = true :=
  by decide +kernel

def abiertas3 : List Nat := (abiertas 36 3 arbol3).map Prod.snd

def arbol7 : Arbol :=
  (.partir (.partir (.partir (.partir (.partir (.regla 11 0 ⟨729, 5⟩)
  (.partir (.partir (.partir (.regla 16 0 ⟨6561, 416⟩)
  (.partir (.partir (.partir (.regla 21 0 ⟨59049, 4159⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 436475⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 370045⟩))
  (.regla 24 0 ⟨177147, 158123⟩))))
  (.regla 19 0 ⟨19683, 12614⟩))
  (.partir (.partir (.regla 21 0 ⟨59049, 11540⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 46198⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 119372⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 112628⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 428171⟩)))
  (.regla 23 2 ⟨118098, 85351⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 154599⟩))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 27 11 ⟨419904, 207087⟩)
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 2603⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 46022⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 467614⟩))))
  (.regla 21 0 ⟨59049, 31838⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 351361⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 318146⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 105649⟩))))
  (.regla 18 2 ⟨13122, 8617⟩))
  (.partir (.partir (.regla 20 7 ⟨34992, 7115⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 421943⟩)))
  (.regla 23 2 ⟨118098, 79815⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 455158⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 347209⟩))
  (.partir .abierta
  .abierta)))
  (.regla 22 9 ⟨69984, 50855⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 24 11 ⟨139968, 103343⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 28 15 ⟨559872, 208319⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 26 13 ⟨279936, 278303⟩))))))))
  (.regla 13 0 ⟨2187, 1648⟩)))
  (.partir (.partir (.regla 13 0 ⟨2187, 281⟩)
  (.partir (.partir (.regla 16 0 ⟨6561, 1031⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 109287⟩))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 27 11 ⟨419904, 161775⟩)
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 34375⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 370823⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.regla 21 0 ⟨59049, 19613⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 55280⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 81140⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 520291⟩))))))
  (.partir (.partir (.regla 21 0 ⟨59049, 12232⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 312697⟩))
  (.regla 24 0 ⟨177147, 119891⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 379127⟩))
  (.partir .abierta
  .abierta))))
  (.regla 19 0 ⟨19683, 17996⟩))))
  (.partir (.partir (.regla 18 2 ⟨13122, 2671⟩)
  (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 7790⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 410266⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 476696⟩))))
  (.regla 21 0 ⟨59049, 39911⟩))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 294013⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 54673⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 260798⟩)
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 28 15 ⟨559872, 147903⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 26 13 ⟨279936, 217887⟩)))
  (.partir (.regla 24 11 ⟨139968, 42927⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 289861⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 22 9 ⟨69984, 60423⟩)))
  (.partir (.regla 20 7 ⟨34992, 16683⟩)
  (.partir (.partir (.regla 23 2 ⟨118098, 28839⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 364595⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 397810⟩))
  (.partir .abierta
  .abierta)))))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 34001⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.regla 21 13 ⟨31104, 16287⟩))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 23 15 ⟨62208, 39615⟩))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 29 21 ⟨497664, 272895⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 27 19 ⟨248832, 210687⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 25 17 ⟨124416, 117375⟩)))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 71368⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 38153⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 69722⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 503164⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 353696⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.regla 19 11 ⟨15552, 12399⟩)))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 36077⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 285190⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 24 0 ⟨177147, 35123⟩)
  (.partir (.regla 26 0 ⟨531441, 185545⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 251975⟩)
  .abierta)))))
  (.partir (.partir (.regla 21 0 ⟨59049, 9925⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 44381⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 73874⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 509392⟩)))))
  (.partir (.partir (.regla 23 2 ⟨118098, 24687⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 359924⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 393139⟩))
  (.partir .abierta
  .abierta))))))
  (.regla 17 9 ⟨7776, 6567⟩)))
  (.partir (.regla 15 2 ⟨4374, 1921⟩)
  (.partir (.partir (.regla 18 2 ⟨13122, 3081⟩)
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 78634⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 45419⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 99421⟩)))
  (.partir (.regla 21 0 ⟨59049, 25610⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 41351⟩)
  (.partir (.regla 26 0 ⟨531441, 194887⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 261317⟩)
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 74482⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 41267⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 71798⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 506278⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 356810⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 149216⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 73587⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 182431⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 298684⟩))
  (.regla 24 0 ⟨177147, 110549⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 365114⟩))
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 58825⟩)))))))))
  (.regla 8 0 ⟨243, 128⟩))
  (.partir (.partir (.regla 10 2 ⟨486, 67⟩)
  (.partir (.partir (.partir (.regla 15 2 ⟨4374, 349⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 2408⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 61189⟩))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 35623⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 12677⟩)
  (.partir (.regla 26 0 ⟨531441, 151876⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 218306⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 46427⟩)))
  (.regla 18 2 ⟨13122, 8463⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 139420⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 35355⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 106205⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.regla 21 0 ⟨59049, 20593⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 322103⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 81875⟩)
  (.partir (.regla 26 0 ⟨531441, 255673⟩)
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 313799⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 31471⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 24 0 ⟨177147, 43124⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 463267⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 529697⟩)))))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 1370⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 45200⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 466381⟩))))
  (.regla 21 0 ⟨59049, 30742⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 350128⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 316913⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 104553⟩))))
  (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 6449⟩)
  (.partir (.regla 26 0 ⟨531441, 142534⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 208964⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 242179⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 524507⟩)))))))
  (.partir (.partir (.regla 19 0 ⟨19683, 3272⟩)
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 14753⟩)
  (.partir (.regla 26 0 ⟨531441, 154990⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 221420⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 49195⟩)))
  (.partir (.partir (.partir (.regla 23 2 ⟨118098, 12289⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 213116⟩)
  .abierta)))
  (.partir (.partir (.partir (.regla 27 11 ⟨419904, 37167⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 194631⟩))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 429014⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 362584⟩))
  (.regla 24 0 ⟨177147, 153149⟩)))
  (.regla 21 0 ⟨59049, 56576⟩)))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 136306⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 32587⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 103091⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.regla 21 0 ⟨59049, 17825⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 318989⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 79799⟩)
  (.partir (.regla 26 0 ⟨531441, 252559⟩)
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 310685⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 28357⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 24 0 ⟨177147, 41048⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 460153⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 526583⟩)))))))
  (.partir (.partir (.partir (.partir (.regla 23 2 ⟨118098, 6753⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 206888⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 240103⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 522431⟩))))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 132154⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))))))
  (.partir (.regla 13 0 ⟨2187, 896⟩)
  (.partir (.partir (.partir (.partir (.partir (.regla 21 0 ⟨59049, 1679⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 433685⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 367255⟩))
  (.regla 24 0 ⟨177147, 156263⟩))))
  (.partir (.partir (.regla 23 2 ⟨118098, 16441⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 217787⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 251002⟩)
  .abierta)))))
  (.regla 18 2 ⟨13122, 8053⟩))
  (.partir (.partir (.regla 20 7 ⟨34992, 6363⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 354799⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 321584⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 108705⟩))))
  (.partir (.partir (.regla 22 9 ⟨69984, 15111⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 246850⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 26 13 ⟨279936, 172575⟩))
  (.partir (.partir (.regla 28 15 ⟨559872, 102591⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 24 11 ⟨139968, 137583⟩))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 269686⟩))
  (.regla 24 0 ⟨177147, 91217⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 336116⟩))
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 33049⟩))
  (.regla 19 0 ⟨19683, 12191⟩))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 12269⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 52466⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 477280⟩))))
  (.regla 21 0 ⟨59049, 40430⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 27 11 ⟨419904, 127791⟩)
  .abierta))
  (.partir (.regla 25 9 ⟨209952, 75303⟩)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 327812⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 114241⟩)))))
  (.regla 16 0 ⟨6561, 6413⟩))))))
  (.partir (.partir (.regla 12 9 ⟨864, 167⟩)
  (.partir (.partir (.regla 15 2 ⟨4374, 759⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 2797⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 24 0 ⟨177147, 24008⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 434593⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 501023⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 285125⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.regla 23 2 ⟨118098, 9867⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 77531⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 110746⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 293429⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 62759⟩)
  (.partir (.regla 26 0 ⟨531441, 226999⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 54154⟩))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 6949⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 35701⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 505175⟩)))))
  (.partir (.regla 21 0 ⟨59049, 20939⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 189632⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 123202⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 170708⟩)))))
  (.regla 18 2 ⟨13122, 12051⟩))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 400340⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 333910⟩))
  (.regla 24 0 ⟨177147, 134033⟩)))
  (.regla 21 0 ⟨59049, 31088⟩))
  (.partir (.partir (.partir (.partir (.regla 27 11 ⟨419904, 14511⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 171975⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 184442⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 104899⟩))))
  (.partir (.regla 19 0 ⟨19683, 5963⟩)
  (.partir (.regla 21 0 ⟨59049, 23707⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 192746⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 126316⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 172784⟩))))))
  (.partir (.partir (.partir (.regla 21 0 ⟨59049, 5254⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 26084⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 437707⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 504137⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 288239⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 79065⟩))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 321454⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 213505⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 180290⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 113860⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 164480⟩))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 495833⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 103480⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 211429⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 178214⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 99363⟩)))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 493757⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.regla 23 2 ⟨118098, 7099⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 74417⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 107632⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 290315⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 60683⟩)
  (.partir (.regla 26 0 ⟨531441, 223885⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 51386⟩)))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 282011⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 21932⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 431479⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 497909⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 531124⟩)))))))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 25 4 ⟨236196, 88983⟩)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.regla 20 17 ⟨13824, 7295⟩))
  (.partir (.partir (.regla 22 19 ⟨27648, 3839⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.regla 24 21 ⟨55296, 10751⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 30 27 ⟨442368, 356351⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.regla 28 25 ⟨221184, 190463⟩)))
  (.partir (.regla 26 23 ⟨110592, 52223⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.regla 23 2 ⟨118098, 2255⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 334688⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 367903⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 118790⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 259954⟩)
  .abierta))))))
  (.regla 18 15 ⟨6912, 5567⟩)))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 366865⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 474814⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 441599⟩)))
  (.regla 23 2 ⟨118098, 97287⟩)))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 225701⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.regla 23 2 ⟨118098, 5023⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 337802⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 371017⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 22259⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 59126⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 487270⟩))))
  (.regla 21 0 ⟨59049, 49310⟩)))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 13955⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 20375⟩)
  (.partir (.regla 26 0 ⟨531441, 163423⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 229853⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 263068⟩)
  .abierta)))))))
  (.regla 16 13 ⟨3456, 2975⟩)))
  (.partir (.regla 14 11 ⟨1728, 815⟩)
  (.partir (.partir (.partir (.partir (.regla 19 0 ⟨19683, 1196⟩)
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 284347⟩))
  (.regla 24 0 ⟨177147, 100991⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 350777⟩))
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 46081⟩)))
  (.partir (.partir (.partir (.regla 23 2 ⟨118098, 9175⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 342473⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 27 11 ⟨419904, 139375⟩)
  .abierta))
  (.partir (.regla 25 9 ⟨209952, 86887⟩)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 26930⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 62240⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 491941⟩))))
  (.regla 21 0 ⟨59049, 53462⟩))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 271891⟩))
  (.regla 24 0 ⟨177147, 92687⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 338321⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 371536⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 122423⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 479485⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 446270⟩)))
  (.regla 23 2 ⟨118098, 101439⟩)))
  (.partir (.regla 21 0 ⟨59049, 27628⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 64297⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 131438⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 130727⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.regla 23 2 ⟨118098, 3639⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 336245⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 369460⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 120347⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 261511⟩)
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 440042⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 157714⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 58069⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 127286⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 124499⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.regla 21 0 ⟨59049, 14711⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 448346⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 381916⟩))
  (.regla 24 0 ⟨177147, 166037⟩))))
  (.partir (.partir (.regla 23 2 ⟨118098, 29473⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 232448⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 265663⟩)
  .abierta)))))))))))))
  (.partir (.partir (.regla 8 0 ⟨243, 37⟩)
  (.partir (.partir (.regla 11 0 ⟨729, 119⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 266410⟩))
  (.regla 24 0 ⟨177147, 89033⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 332840⟩))
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 30137⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 150157⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 44899⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 116942⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.regla 18 2 ⟨13122, 7105⟩))
  (.partir (.partir (.regla 20 7 ⟨34992, 5099⟩)
  (.partir (.partir (.regla 23 2 ⟨118098, 19065⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 220739⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 253954⟩)
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 146005⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 22 9 ⟨69984, 48839⟩))
  (.partir (.partir (.regla 24 11 ⟨139968, 31343⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 26 13 ⟨279936, 66335⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 28 15 ⟨559872, 556223⟩))))))))
  (.partir (.partir (.partir (.partir (.regla 21 0 ⟨59049, 2458⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 23987⟩)
  (.partir (.regla 26 0 ⟨531441, 168841⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 235271⟩)
  .abierta))))
  (.regla 19 0 ⟨19683, 11480⟩))
  (.partir (.partir (.regla 21 0 ⟨59049, 9839⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 442865⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 376435⟩))
  (.regla 24 0 ⟨177147, 162383⟩))))
  (.partir (.partir (.regla 23 2 ⟨118098, 24601⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 226967⟩)
  .abierta)))
  (.partir (.partir (.partir (.regla 27 11 ⟨419904, 48111⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 205575⟩))))))
  (.regla 16 0 ⟨6561, 5465⟩)))
  (.regla 13 0 ⟨2187, 1819⟩)))
  (.partir (.partir (.regla 13 0 ⟨2187, 452⟩)
  (.partir (.partir (.partir (.regla 18 2 ⟨13122, 1159⟩)
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 275492⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 50801⟩)
  (.partir (.regla 26 0 ⟨531441, 209062⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 38210⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 92809⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 59594⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 112021⟩)))))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 13 ⟨279936, 5919⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 28 15 ⟨559872, 495807⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 24 11 ⟨139968, 110895⟩)))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 88657⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 22 9 ⟨69984, 58407⟩)))
  (.partir (.regla 20 7 ⟨34992, 14667⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 163391⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 86187⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 196606⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.regla 27 11 ⟨419904, 2799⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 160263⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 169619⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 91723⟩)))
  (.partir (.regla 21 0 ⟨59049, 17912⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 319087⟩))
  (.regla 24 0 ⟨177147, 124151⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 385517⟩))
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.regla 21 0 ⟨59049, 10531⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 177923⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 111493⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 162902⟩))))
  (.regla 19 0 ⟨19683, 16862⟩)))
  (.regla 16 0 ⟨6561, 6080⟩))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 366314⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 83986⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 50771⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 78134⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 515782⟩))))))
  (.partir (.partir (.regla 21 0 ⟨59049, 8224⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 308188⟩))
  (.regla 24 0 ⟨177147, 116885⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 374618⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 158720⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 82035⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 191935⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.regla 17 9 ⟨7776, 4775⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 401605⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 301960⟩))
  (.regla 24 0 ⟨177147, 112733⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 368390⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 152492⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.regla 19 11 ⟨15552, 10607⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 23 15 ⟨62208, 37823⟩))
  (.partir (.partir (.partir (.regla 27 19 ⟨248832, 22271⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 29 21 ⟨497664, 84479⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 25 17 ⟨124416, 53375⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.regla 21 13 ⟨31104, 14495⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 364238⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))))
  (.partir (.partir (.partir (.regla 18 2 ⟨13122, 1569⟩)
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 408871⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 38671⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 375656⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.regla 21 0 ⟨59049, 23909⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 60113⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 84362⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 525124⟩)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 404719⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 305074⟩))
  (.regla 24 0 ⟨177147, 114809⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 371504⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 155606⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.regla 23 2 ⟨118098, 12837⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 479453⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 512668⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 163910⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 97480⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 153560⟩)))
  (.regla 21 0 ⟨59049, 57124⟩)))))
  (.regla 15 2 ⟨4374, 4279⟩))))))
  (.regla 6 0 ⟨81, 65⟩)))

theorem cubre7 : cubre 36 7 arbol7 = true := by decide +kernel

theorem modulos7 :
    (abiertas 36 7 arbol7).all (fun q => q.1 == MF && decide (q.2 < MF)) = true :=
  by decide +kernel

def abiertas7 : List Nat := (abiertas 36 7 arbol7).map Prod.snd

def arbol15 : Arbol :=
  (.partir (.partir (.partir (.partir (.regla 10 2 ⟨486, 13⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.regla 21 0 ⟨59049, 244⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 33490⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 110900⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 99920⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.regla 19 0 ⟨19683, 10004⟩))
  (.partir (.partir (.regla 21 0 ⟨59049, 7625⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 307514⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 72149⟩)
  (.partir (.regla 26 0 ⟨531441, 241084⟩)
  .abierta))))
  (.partir (.partir (.regla 23 2 ⟨118098, 22387⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 91616⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 27 11 ⟨419904, 361071⟩)))
  (.partir (.regla 25 9 ⟨209952, 98631⟩)
  (.partir .abierta
  .abierta))))))
  (.regla 16 0 ⟨6561, 3497⟩))
  (.partir (.partir (.partir (.regla 20 7 ⟨34992, 2475⟩)
  (.partir (.partir (.regla 23 2 ⟨118098, 16851⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 85388⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 118603⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 10654⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 22 9 ⟨69984, 46215⟩))
  (.partir (.partir (.regla 24 11 ⟨139968, 28719⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 26 13 ⟨279936, 203679⟩))
  (.partir (.partir .abierta
  (.regla 28 15 ⟨559872, 413631⟩))
  (.partir .abierta
  .abierta))))))
  (.partir (.regla 18 2 ⟨13122, 5137⟩)
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 14806⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 42685⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 513032⟩)))))
  (.partir (.regla 21 0 ⟨59049, 27923⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 197489⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 131059⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 175946⟩))))))))
  (.regla 13 0 ⟨2187, 1382⟩))
  (.partir (.partir (.regla 15 2 ⟨4374, 835⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 401450⟩)))
  (.regla 23 2 ⟨118098, 61599⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 434665⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 19477⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 101558⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 85907⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 46837⟩)))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 77603⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 293501⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 62807⟩)
  (.partir (.regla 26 0 ⟨531441, 227071⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 326716⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.regla 18 2 ⟨13122, 5547⟩)
  (.partir (.partir (.regla 21 0 ⟨59049, 13622⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 32360⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 447121⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 513551⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 297653⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 87433⟩))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 330868⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))))
  (.partir (.partir (.partir (.partir (.regla 19 0 ⟨19683, 1085⟩)
  (.partir (.regla 21 0 ⟨59049, 16390⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 34436⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 450235⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 516665⟩))))))
  (.partir (.partir (.partir (.partir (.regla 25 9 ⟨209952, 8007⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 27 11 ⟨419904, 270447⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 38533⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 508361⟩)))))
  (.partir (.regla 21 0 ⟨59049, 23771⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 192818⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 126388⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 172832⟩))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 5983⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 24 0 ⟨177147, 26132⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 437779⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 504209⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 288311⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.regla 23 2 ⟨118098, 12699⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 80717⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 113932⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 296615⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 64883⟩)
  (.partir (.regla 26 0 ⟨531441, 230185⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 56986⟩)))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 3907⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 32997⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 502133⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 286235⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 427399⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 74489⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 290387⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 60731⟩)
  (.partir (.regla 26 0 ⟨531441, 223957⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 323602⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 16363⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 99482⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 82793⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 44069⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 431551⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 58831⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 398336⟩))
  (.partir .abierta
  .abierta)))))))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 398725⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.regla 23 2 ⟨118098, 7509⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 473459⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 506674⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 257561⟩)
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 402877⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 33343⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 369662⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.regla 21 0 ⟨59049, 18581⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 54119⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 80366⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 519130⟩))))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 45815⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 294928⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 24 0 ⟨177147, 41615⟩)
  (.partir (.regla 26 0 ⟨531441, 195283⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 261713⟩)
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 267941⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 45767⟩)
  (.partir (.regla 26 0 ⟨531441, 201511⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 31498⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 85258⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 52043⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 105309⟩))))
  (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 7016⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 409105⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 475535⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 508750⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 259637⟩)
  .abierta))))))
  (.partir (.partir (.regla 19 0 ⟨19683, 3776⟩)
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 15320⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 421561⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 487991⟩))))
  (.regla 21 0 ⟨59049, 49951⟩)))
  (.partir (.partir (.partir (.regla 23 2 ⟨118098, 13045⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 479687⟩))))
  (.partir (.partir (.partir .abierta
  (.regla 27 11 ⟨419904, 247791⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 195303⟩))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 164144⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 97714⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 153716⟩)))
  (.regla 21 0 ⟨59049, 57332⟩))))))
  (.partir (.regla 15 2 ⟨4374, 1245⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 268979⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 61945⟩))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 302194⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 13244⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 418447⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 484877⟩))))
  (.regla 21 0 ⟨59049, 47183⟩)))
  (.regla 18 2 ⟨13122, 9135⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 405991⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 36111⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 372776⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.regla 21 0 ⟨59049, 21349⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 57233⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 82442⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 522244⟩))))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 48929⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 298042⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 24 0 ⟨177147, 43691⟩)
  (.partir (.regla 26 0 ⟨531441, 198397⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 264827⟩)
  .abierta)))))))))
  (.regla 12 9 ⟨864, 551⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 133264⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 29883⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 100049⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 415592⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 25315⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 203846⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 419744⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 353314⟩))
  (.regla 24 0 ⟨177147, 146969⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 452959⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 8573⟩)
  (.partir (.regla 26 0 ⟨531441, 145720⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 212150⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 40955⟩))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 29467⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 55717⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 527693⟩))))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 135340⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 35695⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 112370⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 102125⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 417668⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.regla 23 2 ⟨118098, 9585⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 210074⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 243289⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 425972⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 359542⟩))
  (.regla 24 0 ⟨177147, 151121⟩)))
  (.regla 21 0 ⟨59049, 53872⟩))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 110215⟩))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 27 11 ⟨419904, 372655⟩))))
  (.partir (.regla 23 2 ⟨118098, 35419⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 106277⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.regla 21 0 ⟨59049, 20657⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 322175⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 81923⟩)
  (.partir (.regla 26 0 ⟨531441, 255745⟩)
  .abierta)))))
  (.partir (.partir (.regla 21 0 ⟨59049, 13276⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 48151⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 120674⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 114581⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.regla 19 0 ⟨19683, 18692⟩)))))
  (.regla 14 11 ⟨1728, 1199⟩))
  (.partir (.partir (.partir (.partir (.partir (.regla 22 19 ⟨27648, 767⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 24 21 ⟨55296, 35327⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 26 23 ⟨110592, 76799⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 30 27 ⟨442368, 159743⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 28 25 ⟨221184, 215039⟩))))))
  (.partir (.regla 20 17 ⟨13824, 4223⟩)
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 25 4 ⟨236196, 115227⟩)
  (.partir .abierta
  .abierta)))))))
  (.partir (.regla 18 15 ⟨6912, 2495⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 23758⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 414035⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.regla 23 2 ⟨118098, 28499⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 98492⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 131707⟩)
  .abierta)
  (.partir .abierta
  .abierta))))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 134821⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 31267⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 101606⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.regla 21 0 ⟨59049, 16505⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 317504⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 78809⟩)
  (.partir (.regla 26 0 ⟨531441, 251074⟩)
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 309200⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 26872⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 24 0 ⟨177147, 40058⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 458668⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 525098⟩)))))))
  (.partir (.partir (.partir (.partir (.regla 23 2 ⟨118098, 5433⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 205403⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 238618⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 520946⟩))))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 130669⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.regla 16 13 ⟨3456, 3359⟩))))))
  (.partir (.regla 8 0 ⟨243, 74⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.regla 18 2 ⟨13122, 165⟩)
  (.partir (.partir (.partir (.regla 23 2 ⟨118098, 7567⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 340664⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 373879⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 25121⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 61034⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 490132⟩))))
  (.regla 21 0 ⟨59049, 51854⟩))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 270082⟩))
  (.regla 24 0 ⟨177147, 91481⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 336512⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 369727⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 120614⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 477676⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 444461⟩)))
  (.regla 23 2 ⟨118098, 99831⟩)))
  (.partir (.regla 21 0 ⟨59049, 26020⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 62488⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 130232⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 128918⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.regla 15 2 ⟨4374, 2407⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 266968⟩))
  (.regla 24 0 ⟨177147, 89405⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 333398⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 366613⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 117500⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.regla 19 11 ⟨15552, 8943⟩))
  (.partir (.partir (.partir (.regla 23 15 ⟨62208, 5055⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.regla 25 17 ⟨124416, 20607⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 29 21 ⟨497664, 51711⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 27 19 ⟨248832, 238335⟩)))))
  (.partir (.regla 21 13 ⟨31104, 12831⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 329246⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.partir (.regla 17 9 ⟨7776, 3111⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 273196⟩))
  (.regla 24 0 ⟨177147, 93557⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 339626⟩))
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 36169⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 156943⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 50931⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 123728⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 15779⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 54806⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 480790⟩))))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 48994⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 331322⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))))
  (.partir (.regla 13 0 ⟨2187, 767⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 134627⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 60619⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 132615⟩))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 27 11 ⟨419904, 395055⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 284095⟩))
  (.regla 24 0 ⟨177147, 100823⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 350525⟩))
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 45857⟩)))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 142931⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 76501⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 139574⟩)))
  (.regla 21 0 ⟨59049, 38476⟩))
  (.regla 19 0 ⟨19683, 15809⟩)))
  (.regla 16 0 ⟨6561, 4676⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 24 11 ⟨139968, 74031⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 28 15 ⟨559872, 458943⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.regla 26 13 ⟨279936, 248991⟩))))
  (.partir (.regla 22 9 ⟨69984, 21543⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 53665⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.regla 20 7 ⟨34992, 12795⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 161614⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 55083⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 128399⟩)
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.regla 21 0 ⟨59049, 7106⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 27473⟩)
  (.partir (.regla 26 0 ⟨531441, 174070⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 240500⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 24602⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 80917⟩))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 57817⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.regla 18 2 ⟨13122, 12877⟩))))))
  (.partir (.regla 11 0 ⟨729, 329⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 659⟩)
  (.partir (.regla 26 0 ⟨531441, 133849⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 200279⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 30403⟩))
  (.regla 19 0 ⟨19683, 10427⟩))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 407873⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 341443⟩))
  (.regla 24 0 ⟨177147, 139055⟩)))
  (.regla 21 0 ⟨59049, 37784⟩))
  (.partir (.partir (.partir (.partir (.regla 27 11 ⟨419904, 20463⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 177927⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 191975⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 111595⟩)))))
  (.regla 16 0 ⟨6561, 4061⟩))
  (.partir (.partir (.partir (.regla 20 7 ⟨34992, 3227⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 218962⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 185747⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 106059⟩))))
  (.partir (.partir (.regla 22 9 ⟨69984, 11975⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 111013⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 26 13 ⟨279936, 29471⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 28 15 ⟨559872, 519359⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 24 11 ⟨139968, 134447⟩)))))
  (.partir (.regla 18 2 ⟨13122, 5701⟩)
  (.partir (.partir (.partir (.regla 23 2 ⟨118098, 13795⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 81950⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 115165⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 297848⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 65705⟩)
  (.partir (.regla 26 0 ⟨531441, 231418⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 58082⟩))))))
  (.regla 13 0 ⟨2187, 2134⟩))))))
  (.partir (.regla 6 0 ⟨81, 29⟩)
  (.partir (.partir (.partir (.partir (.regla 13 0 ⟨2187, 118⟩)
  (.partir (.partir (.partir (.partir (.regla 20 7 ⟨34992, 1211⟩)
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 17758⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 45309⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 515984⟩))))))
  (.partir (.partir (.regla 22 9 ⟨69984, 9959⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 441250⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 28 15 ⟨559872, 307391⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 26 13 ⟨279936, 97439⟩)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 24 11 ⟨139968, 62447⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.regla 18 2 ⟨13122, 4189⟩)
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 412187⟩)))
  (.regla 23 2 ⟨118098, 71143⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 445402⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 30214⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 108716⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 96644⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 56381⟩)))))
  (.partir (.regla 16 0 ⟨6561, 2549⟩)
  (.partir (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 4919⟩)
  (.partir (.regla 26 0 ⟨531441, 140239⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 206669⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 36083⟩))
  (.partir (.partir (.partir (.regla 25 9 ⟨209952, 18951⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 27 11 ⟨419904, 281391⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 50845⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 522212⟩))))))
  (.partir (.regla 19 0 ⟨19683, 9293⟩)
  (.partir (.regla 21 0 ⟨59049, 28702⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 43670⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 464086⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 530516⟩))))))))))
  (.regla 11 0 ⟨729, 443⟩))
  (.partir (.partir (.partir (.regla 15 2 ⟨4374, 391⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 135308⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 68878⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 134492⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 168523⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 450851⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 276472⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 39081⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 243257⟩)
  .abierta))))
  (.partir (.regla 21 0 ⟨59049, 24319⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 459155⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 392725⟩))
  (.regla 24 0 ⟨177147, 173243⟩))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 139460⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 64915⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 172675⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 288928⟩))
  (.regla 24 0 ⟨177147, 104045⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 355358⟩))
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 50153⟩)))
  (.regla 18 2 ⟨13122, 11775⟩))))
  (.partir (.partir (.regla 17 9 ⟨7776, 1319⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 138422⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 71992⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 136568⟩)))
  (.regla 21 0 ⟨59049, 34468⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 487180⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 453965⟩)))
  (.regla 23 2 ⟨118098, 108279⟩))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 279586⟩))
  (.regla 24 0 ⟨177147, 97817⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 346016⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 379231⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 130118⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.regla 23 15 ⟨62208, 3263⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 25 17 ⟨124416, 81023⟩))
  (.partir (.partir (.regla 27 19 ⟨248832, 49919⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 29 21 ⟨497664, 360959⟩))
  (.partir .abierta
  .abierta)))))
  (.partir (.regla 21 13 ⟨31104, 11039⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 128042⟩)
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.regla 19 11 ⟨15552, 7151⟩)
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 447737⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 165409⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 65764⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 132416⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 132194⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))))))
  (.partir (.regla 13 0 ⟨2187, 938⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.regla 24 11 ⟨139968, 2031⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 26 13 ⟨279936, 37023⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 28 15 ⟨559872, 246975⟩)
  .abierta))))
  (.partir (.regla 22 9 ⟨69984, 19527⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 383902⟩))
  (.partir .abierta
  .abierta)))))
  (.partir (.regla 20 7 ⟨34992, 10779⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 491851⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 458636⟩)))
  (.regla 23 2 ⟨118098, 112431⟩)))))
  (.partir (.partir (.partir (.regla 21 0 ⟨59049, 5405⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 39296⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 70484⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 504307⟩)))))
  (.partir (.partir (.regla 23 2 ⟨118098, 20167⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 354839⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 388054⟩))
  (.partir .abierta
  .abierta)))))
  (.regla 18 2 ⟨13122, 11365⟩)))
  (.partir (.regla 16 0 ⟨6561, 3164⟩)
  (.partir (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 5438⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 406738⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 473168⟩))))
  (.regla 21 0 ⟨59049, 36775⟩))
  (.regla 19 0 ⟨19683, 14675⟩))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 149321⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 82891⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 143834⟩)))
  (.regla 21 0 ⟨59049, 44156⟩))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 27 11 ⟨419904, 236079⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 183591⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 464864⟩)))
  (.regla 23 2 ⟨118098, 117967⟩))))))))))
  (.regla 8 0 ⟨243, 226⟩))))

theorem cubre15 : cubre 36 15 arbol15 = true := by decide +kernel

theorem modulos15 :
    (abiertas 36 15 arbol15).all (fun q => q.1 == MF && decide (q.2 < MF)) = true :=
  by decide +kernel

def abiertas15 : List Nat := (abiertas 36 15 arbol15).map Prod.snd

def arbol19 : Arbol :=
  (.partir (.partir (.regla 6 0 ⟨81, 11⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 265804⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 22 9 ⟨69984, 35079⟩))
  (.partir (.partir (.regla 24 11 ⟨139968, 17583⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 26 13 ⟨279936, 192543⟩))
  (.partir (.partir (.regla 28 15 ⟨559872, 122559⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.regla 23 2 ⟨118098, 7455⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 340538⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 373753⟩))
  (.partir .abierta
  .abierta))))
  (.regla 20 7 ⟨34992, 26331⟩)))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 269956⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 33289⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 236741⟩)
  .abierta))))
  (.partir (.regla 21 0 ⟨59049, 18527⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 452639⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 386209⟩))
  (.regla 24 0 ⟨177147, 168899⟩)))))
  (.regla 18 2 ⟨13122, 9907⟩)))
  (.partir (.regla 16 0 ⟨6561, 1706⟩)
  (.partir (.partir (.regla 19 0 ⟨19683, 3740⟩)
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 288640⟩))
  (.regla 24 0 ⟨177147, 103853⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 355070⟩))
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 49897⟩)))
  (.partir (.partir (.partir (.regla 23 2 ⟨118098, 12991⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 346766⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 27 11 ⟨419904, 142767⟩)
  .abierta))
  (.partir (.regla 25 9 ⟨209952, 90279⟩)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 31223⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 65102⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 496234⟩))))
  (.regla 21 0 ⟨59049, 57278⟩))))))
  (.regla 13 0 ⟨2187, 1181⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 332753⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 17210⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 55760⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 482221⟩))))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 50425⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 274627⟩))
  (.regla 24 0 ⟨177147, 94511⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 341057⟩))
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 37441⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 158374⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 52203⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 125159⟩)
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.regla 21 0 ⟨59049, 4226⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 25313⟩)
  (.partir (.regla 26 0 ⟨531441, 170830⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 237260⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 21362⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 78037⟩))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 54577⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.regla 18 2 ⟨13122, 10317⟩)))
  (.regla 15 2 ⟨4374, 2821⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 29 21 ⟨497664, 250367⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 27 19 ⟨248832, 188159⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 25 17 ⟨124416, 94847⟩)))
  (.partir (.regla 23 15 ⟨62208, 17087⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 9944⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.regla 21 13 ⟨31104, 24863⟩)))
  (.partir (.regla 19 11 ⟨15552, 5423⟩)
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 14096⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 53684⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 479107⟩))))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 47311⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 329639⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.regla 23 2 ⟨118098, 3303⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 335867⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 369082⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 20324⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 57836⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 485335⟩))))
  (.regla 21 0 ⟨59049, 47590⟩)))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 12020⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 19085⟩)
  (.partir (.regla 26 0 ⟨531441, 161488⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 227918⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 261133⟩)
  .abierta))))))
  (.regla 17 9 ⟨7776, 7367⟩)))))
  (.partir (.partir (.regla 13 0 ⟨2187, 361⟩)
  (.partir (.partir (.regla 16 0 ⟨6561, 1091⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 404114⟩)))
  (.regla 23 2 ⟨118098, 63967⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 135591⟩))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 27 11 ⟨419904, 188079⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 22141⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 103334⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 88571⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 49205⟩)))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 412418⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 345988⟩))
  (.regla 24 0 ⟨177147, 142085⟩)))
  (.regla 21 0 ⟨59049, 41824⟩))
  (.regla 19 0 ⟨19683, 18041⟩))))
  (.partir (.partir (.regla 18 2 ⟨13122, 2731⟩)
  (.partir (.partir (.regla 21 0 ⟨59049, 10454⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 29984⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 443557⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 509987⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 294089⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 84265⟩))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 327304⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 24 11 ⟨139968, 77999⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 28 15 ⟨559872, 182975⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 26 13 ⟨279936, 252959⟩))))
  (.partir (.regla 22 9 ⟨69984, 25511⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 323152⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.regla 20 7 ⟨34992, 16763⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 431101⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 58431⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 397886⟩))
  (.partir .abierta
  .abierta)))))))))
  (.regla 11 0 ⟨729, 605⟩)))
  (.regla 8 0 ⟨243, 199⟩)))
  (.partir (.partir (.regla 8 0 ⟨243, 47⟩)
  (.partir (.partir (.partir (.regla 13 0 ⟨2187, 190⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.regla 23 2 ⟨118098, 1083⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 67649⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 100864⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.regla 20 7 ⟨34992, 18779⟩))
  (.partir (.partir (.partir (.regla 24 11 ⟨139968, 10031⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 26 13 ⟨279936, 184991⟩))
  (.partir (.partir .abierta
  (.regla 28 15 ⟨559872, 394943⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.regla 22 9 ⟨69984, 27527⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 524356⟩)))))))
  (.partir (.regla 18 2 ⟨13122, 4243⟩)
  (.partir (.partir (.regla 21 0 ⟨59049, 12155⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 179750⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 113320⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 164120⟩))))
  (.partir (.partir (.regla 23 2 ⟨118098, 26917⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 495293⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 528508⟩))))))))
  (.partir (.regla 16 0 ⟨6561, 2603⟩)
  (.partir (.partir (.partir (.partir (.regla 23 2 ⟨118098, 6619⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 73877⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 27 11 ⟨419904, 347055⟩)))
  (.partir (.regla 25 9 ⟨209952, 84615⟩)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 289775⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 60323⟩)
  (.partir (.regla 26 0 ⟨531441, 223345⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 50906⟩)))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 15751⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 99074⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 82181⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 43525⟩))
  (.regla 19 0 ⟨19683, 19175⟩))))))
  (.regla 11 0 ⟨729, 491⟩))
  (.partir (.partir (.partir (.regla 15 2 ⟨4374, 463⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 2516⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 12749⟩)
  (.partir (.regla 26 0 ⟨531441, 151984⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 218414⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 251629⟩)
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 10820⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 51500⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 475831⟩))))
  (.regla 21 0 ⟨59049, 39142⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 359578⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 326363⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 112953⟩)))))
  (.partir (.partir (.partir (.regla 21 0 ⟨59049, 5927⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 438464⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 372034⟩))
  (.regla 24 0 ⟨177147, 159449⟩))))
  (.partir (.partir (.regla 23 2 ⟨118098, 20689⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 222566⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 255781⟩)
  .abierta)))))
  (.regla 18 2 ⟨13122, 11829⟩))))
  (.partir (.partir (.regla 17 9 ⟨7776, 1383⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 5630⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 64053⟩))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 38845⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 14825⟩)
  (.partir (.regla 26 0 ⟨531441, 155098⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 221528⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 49291⟩)))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 213224⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 429122⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 362692⟩))
  (.regla 24 0 ⟨177147, 153221⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 462337⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 27 19 ⟨248832, 127743⟩))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 29 21 ⟨497664, 438783⟩))))
  (.partir (.regla 25 17 ⟨124416, 34431⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.regla 23 15 ⟨62208, 18879⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 211148⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.regla 21 13 ⟨31104, 26655⟩)))
  (.partir (.regla 19 11 ⟨15552, 7215⟩)
  (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 10673⟩)
  (.partir (.regla 26 0 ⟨531441, 148870⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 215300⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 248515⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 530843⟩))))))))))
  (.partir (.regla 13 0 ⟨2187, 1010⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 467008⟩))))
  (.regla 22 9 ⟨69984, 37095⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 24 11 ⟨139968, 89583⟩))
  (.partir (.partir (.partir .abierta
  (.regla 28 15 ⟨559872, 334527⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 26 13 ⟨279936, 124575⟩)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 10301⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 68205⟩))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 43516⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.regla 20 7 ⟨34992, 28347⟩)))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 471160⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 437945⟩)))
  (.regla 23 2 ⟨118098, 94039⟩)))
  (.partir (.regla 21 0 ⟨59049, 20228⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 55972⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 125888⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 122402⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.regla 18 2 ⟨13122, 11419⟩)))
  (.partir (.regla 16 0 ⟨6561, 3218⟩)
  (.partir (.partir (.regla 19 0 ⟨19683, 4874⟩)
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 24833⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 60842⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 489844⟩))))
  (.regla 21 0 ⟨59049, 51598⟩)))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 16529⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 73741⟩))
  (.partir (.partir (.regla 25 9 ⟨209952, 39303⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 27 11 ⟨419904, 301743⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 22091⟩)
  (.partir (.regla 26 0 ⟨531441, 165997⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 232427⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 58979⟩))))))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 77⟩)
  (.partir (.regla 26 0 ⟨531441, 132976⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 199406⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 29627⟩))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 16723⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 44389⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 514949⟩))))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 407000⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 340570⟩))
  (.regla 24 0 ⟨177147, 138473⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 440215⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 191102⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 402848⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.regla 23 2 ⟨118098, 18555⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 87305⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 120520⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 12571⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.regla 16 13 ⟨3456, 1823⟩))
  (.partir (.partir (.regla 18 15 ⟨6912, 959⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 437101⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 13609⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 41621⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 511835⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 295937⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.regla 20 17 ⟨13824, 2687⟩)
  (.partir (.partir (.partir (.partir (.regla 25 4 ⟨236196, 10251⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 28 25 ⟨221184, 116735⟩))
  (.partir (.partir (.regla 30 27 ⟨442368, 61439⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 26 23 ⟨110592, 89087⟩)))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 24 21 ⟨55296, 47615⟩)))
  (.partir (.regla 22 19 ⟨27648, 13055⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 299570⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 17242⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 24 0 ⟨177147, 33638⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 449038⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 515468⟩))))))
  (.partir (.partir (.regla 21 0 ⟨59049, 7945⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 307874⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 72389⟩)
  (.partir (.regla 26 0 ⟨531441, 241444⟩)
  .abierta))))
  (.partir (.partir (.regla 23 2 ⟨118098, 22707⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 91976⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 125191⟩)
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 3191⟩)
  (.partir (.regla 26 0 ⟨531441, 137647⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 204077⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 33779⟩))
  (.partir (.partir (.partir (.regla 25 9 ⟨209952, 16903⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 27 11 ⟨419904, 279343⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 48541⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 519620⟩))))))
  (.partir (.regla 19 0 ⟨19683, 7757⟩)
  (.partir (.regla 21 0 ⟨59049, 26398⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 41942⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 461494⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 527924⟩))))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 334861⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 301646⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 68237⟩)
  (.partir (.regla 26 0 ⟨531441, 235216⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 85748⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 409595⟩)))
  (.regla 23 2 ⟨118098, 68839⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 442810⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 27622⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 106988⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 94052⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 54077⟩))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 438658⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 15166⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 43005⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 513392⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 297494⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))))
  (.regla 14 11 ⟨1728, 1391⟩)))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.regla 23 2 ⟨118098, 333⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 465386⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 498601⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 149843⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 83413⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 144182⟩)))
  (.regla 21 0 ⟨59049, 44620⟩)))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 141539⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 291007⟩))
  (.regla 24 0 ⟨177147, 105431⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 357437⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 390652⟩))
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.regla 21 0 ⟨59049, 4024⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 303463⟩))
  (.regla 24 0 ⟨177147, 113735⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 369893⟩))
  (.partir .abierta
  .abierta))))
  (.regla 19 0 ⟨19683, 12524⟩))
  (.partir (.partir (.regla 21 0 ⟨59049, 11405⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 46046⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 74984⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 511057⟩)))))
  (.partir (.partir (.regla 23 2 ⟨118098, 26167⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 361589⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 27 11 ⟨419904, 154479⟩)
  .abierta))
  (.partir (.regla 25 9 ⟨209952, 101991⟩)
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 1634⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 401032⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 467462⟩))))
  (.regla 21 0 ⟨59049, 31703⟩))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 284779⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 46465⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 251564⟩)
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 143615⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 77185⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 140030⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 176830⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 459158⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 139463⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.regla 23 2 ⟨118098, 20631⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 355361⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 388576⟩))
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 280627⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))))
  (.partir (.partir (.partir (.partir (.partir (.regla 21 0 ⟨59049, 1256⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 300349⟩))
  (.regla 24 0 ⟨177147, 111659⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 366779⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 150881⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 75067⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 184096⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.regla 18 2 ⟨13122, 7677⟩))
  (.partir (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 3710⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 404146⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 470576⟩))))
  (.regla 21 0 ⟨59049, 34471⟩))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 287893⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 49233⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 254678⟩)
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 146729⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 80299⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 142106⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 179944⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 462272⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.regla 15 2 ⟨4374, 3675⟩)))
  (.regla 12 9 ⟨864, 743⟩)))
  (.partir (.regla 10 2 ⟨486, 229⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 505⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 29973⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 498731⟩)))))
  (.regla 20 7 ⟨34992, 18027⟩))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 28 15 ⟨559872, 289215⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 26 13 ⟨279936, 79263⟩)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 24 11 ⟨139968, 44271⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 423997⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 22 9 ⟨69984, 61767⟩))))
  (.partir (.regla 18 2 ⟨13122, 3679⟩)
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 12961⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 97214⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 79391⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 41045⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 428149⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 55807⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 394934⟩))
  (.partir .abierta
  .abierta)))))))
  (.partir (.regla 16 0 ⟨6561, 2039⟩)
  (.partir (.partir (.partir (.partir (.partir (.regla 25 9 ⟨209952, 5319⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 27 11 ⟨419904, 267759⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 35509⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 504959⟩)))))
  (.partir (.regla 21 0 ⟨59049, 20747⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 189416⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 122986⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 170564⟩)))))
  (.partir (.partir (.regla 21 0 ⟨59049, 13366⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 32168⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 446833⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 513263⟩)))))
  (.regla 19 0 ⟨19683, 18752⟩)))))
  (.regla 13 0 ⟨2187, 1625⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir (.regla 21 0 ⟨59049, 910⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 22826⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 432820⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 499250⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 283352⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 74721⟩))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 316567⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 208618⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 175403⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 108973⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 161222⟩))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 490946⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.regla 18 2 ⟨13122, 4089⟩)
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 212770⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 179555⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 100555⟩)))
  (.partir (.regla 21 0 ⟨59049, 26744⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 329023⟩))
  (.regla 24 0 ⟨177147, 130775⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 395453⟩))
  (.partir .abierta
  .abierta)))))))
  (.regla 15 2 ⟨4374, 3265⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 168137⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 417250⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 46119⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 384035⟩))
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 309301⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 205504⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 172289⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 105859⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 159146⟩))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 487832⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 280238⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 71953⟩))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 313453⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 20750⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 429706⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 496136⟩))))
  (.regla 21 0 ⟨59049, 57191⟩)))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 170213⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 419326⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 319681⟩))
  (.regla 24 0 ⟨177147, 124547⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 386111⟩))
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.regla 21 0 ⟨59049, 11059⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 178517⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 112087⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 163298⟩))))
  (.partir (.partir (.regla 23 2 ⟨118098, 25821⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 494060⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 527275⟩)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 8290⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 94100⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 74720⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 36893⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 124647⟩))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 27 11 ⟨419904, 177135⟩)
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 51655⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 390263⟩))
  (.partir .abierta
  .abierta)))))
  (.partir (.regla 19 0 ⟨19683, 9833⟩)
  (.partir (.regla 21 0 ⟨59049, 29512⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 332137⟩))
  (.regla 24 0 ⟨177147, 132851⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 398567⟩))
  (.partir .abierta
  .abierta))))))))))))))

theorem cubre19 : cubre 36 19 arbol19 = true := by decide +kernel

theorem modulos19 :
    (abiertas 36 19 arbol19).all (fun q => q.1 == MF && decide (q.2 < MF)) = true :=
  by decide +kernel

def abiertas19 : List Nat := (abiertas 36 19 arbol19).map Prod.snd

def arbol27 : Arbol :=
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 132886⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 29547⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 99671⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.regla 21 0 ⟨59049, 14785⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 315569⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 77519⟩)
  (.partir (.regla 26 0 ⟨531441, 249139⟩)
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 307265⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 24937⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 24 0 ⟨177147, 38768⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 456733⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 523163⟩)))))))
  (.regla 17 9 ⟨7776, 3911⟩))
  (.partir (.partir (.regla 19 11 ⟨15552, 1967⟩)
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 342556⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 309341⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 73367⟩)
  (.partir (.regla 26 0 ⟨531441, 242911⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 93443⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 305189⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.regla 21 13 ⟨31104, 21407⟩))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 23 15 ⟨62208, 44735⟩))
  (.partir (.partir (.partir (.partir (.regla 29 21 ⟨497664, 29183⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 27 19 ⟨248832, 215807⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 25 17 ⟨124416, 122495⟩)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 1064⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 44996⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 466075⟩))))
  (.regla 21 0 ⟨59049, 30470⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 349822⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 316607⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 104281⟩))))
  (.regla 18 2 ⟨13122, 7401⟩))
  (.partir (.partir (.partir (.regla 21 0 ⟨59049, 4636⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 38431⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 114194⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 104861⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 420404⟩)))
  (.regla 23 2 ⟨118098, 78447⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 453619⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 345670⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 312455⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 75443⟩)
  (.partir (.regla 26 0 ⟨531441, 246025⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 96557⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.regla 15 2 ⟨4374, 3307⟩)))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 545⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 59533⟩))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 33760⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 11435⟩)
  (.partir (.regla 26 0 ⟨531441, 150013⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 216443⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 44771⟩)))
  (.regla 18 2 ⟨13122, 6991⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 137557⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 33699⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 104342⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.regla 20 7 ⟨34992, 22443⟩))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 28 15 ⟨559872, 433599⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.regla 26 13 ⟨279936, 223647⟩)))
  (.partir (.regla 24 11 ⟨139968, 48687⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 29608⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 22 9 ⟨69984, 66183⟩)))))
  (.partir (.partir (.partir (.regla 19 0 ⟨19683, 1553⟩)
  (.partir (.regla 21 0 ⟨59049, 17092⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 52444⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 123536⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 118874⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 113607⟩))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 27 11 ⟨419904, 376047⟩))))
  (.partir (.regla 23 2 ⟨118098, 39235⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 110570⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.regla 21 0 ⟨59049, 24473⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 326468⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 84785⟩)
  (.partir (.regla 26 0 ⟨531441, 260038⟩)
  .abierta))))))
  (.regla 16 0 ⟨6561, 5351⟩)))
  (.regla 13 0 ⟨2187, 1667⟩)))
  (.partir (.regla 11 0 ⟨729, 200⟩)
  (.partir (.regla 13 0 ⟨2187, 847⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.regla 27 11 ⟨419904, 1455⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 158919⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 167918⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 90211⟩)))
  (.partir (.regla 21 0 ⟨59049, 16400⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 317386⟩))
  (.regla 24 0 ⟨177147, 123017⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 383816⟩))
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.regla 21 0 ⟨59049, 9019⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 176222⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 109792⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 161768⟩))))
  (.regla 19 0 ⟨19683, 15854⟩)))
  (.regla 16 0 ⟨6561, 4736⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir (.regla 26 13 ⟨279936, 4127⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 28 15 ⟨559872, 494015⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 24 11 ⟨139968, 109103⟩)))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 86956⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 22 9 ⟨69984, 56615⟩)))
  (.partir (.regla 20 7 ⟨34992, 12875⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 161690⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 84675⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 194905⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 273791⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 49667⟩)
  (.partir (.regla 26 0 ⟨531441, 207361⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 36698⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 91108⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 57893⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 110509⟩))))
  (.regla 18 2 ⟨13122, 12937⟩)))))))
  (.regla 8 0 ⟨243, 145⟩))
  (.regla 6 0 ⟨81, 56⟩))
  (.partir (.partir (.partir (.partir (.partir (.regla 14 11 ⟨1728, 47⟩)
  (.partir (.partir (.partir (.partir (.partir (.regla 21 0 ⟨59049, 974⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 22874⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 432892⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 499322⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 283424⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 74785⟩))
  (.partir (.partir (.regla 25 9 ⟨209952, 40231⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 27 11 ⟨419904, 92719⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.regla 19 0 ⟨19683, 5570⟩)
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 291728⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 61625⟩)
  (.partir (.regla 26 0 ⟨531441, 225298⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 52642⟩))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 5248⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 92072⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 71678⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 34189⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 420436⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 48951⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 387221⟩))
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 279272⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 53321⟩)
  (.partir (.regla 26 0 ⟨531441, 212842⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 312487⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 63374⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 202462⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 277196⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 69249⟩))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 310411⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 61298⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 206614⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 173399⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 95083⟩)))
  (.partir (.regla 21 0 ⟨59049, 21272⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 322867⟩))
  (.regla 24 0 ⟨177147, 126671⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 389297⟩))
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 380993⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 98665⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 65450⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 87920⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 530461⟩))))))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 166652⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 415765⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 44799⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 382550⟩))
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 307816⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 204019⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 170804⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 104374⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 158156⟩))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 486347⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 278753⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 70633⟩))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 311968⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 19760⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 428221⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 494651⟩))))
  (.regla 21 0 ⟨59049, 55871⟩)))))
  (.regla 16 13 ⟨3456, 2207⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 200905⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 275639⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 67865⟩))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 308854⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 59741⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.regla 18 15 ⟨6912, 4799⟩))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 23 ⟨110592, 3071⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 28 25 ⟨221184, 141311⟩))
  (.partir (.partir .abierta
  (.regla 30 27 ⟨442368, 307199⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.regla 24 21 ⟨55296, 16895⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.regla 22 19 ⟨27648, 9983⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 25 4 ⟨236196, 36495⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.regla 20 17 ⟨13824, 13439⟩))))))
  (.partir (.regla 12 9 ⟨864, 263⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 133697⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 67267⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 133418⟩)))
  (.regla 21 0 ⟨59049, 30268⟩))
  (.regla 19 0 ⟨19683, 10337⟩))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 274861⟩))
  (.regla 24 0 ⟨177147, 94667⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 341291⟩))
  (.partir .abierta
  .abierta)))
  (.regla 21 0 ⟨59049, 37649⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 125319⟩))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 27 11 ⟨419904, 387759⟩))))
  (.partir (.regla 23 2 ⟨118098, 52411⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 125393⟩)
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 436784⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 154456⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 54811⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 125114⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 121241⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.regla 21 0 ⟨59049, 11815⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 445088⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 378658⟩))
  (.regla 24 0 ⟨177147, 163865⟩))))
  (.partir (.partir (.regla 23 2 ⟨118098, 26577⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 229190⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 262405⟩)
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 434708⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 152380⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 46875⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 119165⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 44431⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 472075⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 438860⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 372430⟩))
  (.regla 24 0 ⟨177147, 159713⟩))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 222962⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 15368⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 72709⟩))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 48583⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 21317⟩)
  (.partir (.regla 26 0 ⟨531441, 164836⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 231266⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 57947⟩))))))
  (.partir (.partir (.partir (.partir (.partir (.regla 21 0 ⟨59049, 1666⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 23393⟩)
  (.partir (.regla 26 0 ⟨531441, 167950⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 234380⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 18482⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 75477⟩))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 51697⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 475189⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 441974⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 375544⟩))
  (.regla 24 0 ⟨177147, 161789⟩))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 226076⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.regla 18 2 ⟨13122, 4761⟩)
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 479341⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 446126⟩)))
  (.regla 23 2 ⟨118098, 101311⟩)))
  (.partir (.regla 21 0 ⟨59049, 27500⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 64153⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 131342⟩))
  (.partir (.partir (.regla 26 0 ⟨531441, 130583⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))))
  (.regla 15 2 ⟨4374, 4161⟩)))))
  (.partir (.regla 10 2 ⟨486, 175⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 465458⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 149915⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 83485⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 144230⟩)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 183130⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 5834⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 407332⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 473762⟩))))
  (.regla 21 0 ⟨59049, 37303⟩))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 291079⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 52065⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 257864⟩)
  .abierta))))))
  (.partir (.partir (.partir (.regla 21 0 ⟨59049, 4088⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 303535⟩))
  (.regla 24 0 ⟨177147, 113783⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 369965⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 154067⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 77899⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 147975⟩))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 27 11 ⟨419904, 410415⟩))))))
  (.partir (.regla 19 0 ⟨19683, 7646⟩)
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 162371⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 95941⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 152534⟩)))
  (.regla 21 0 ⟨59049, 55756⟩)))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 1682⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 401104⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 467534⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 500749⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 251636⟩)
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 77257⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 44042⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 98197⟩)))
  (.partir (.regla 21 0 ⟨59049, 24386⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 40433⟩)
  (.partir (.regla 26 0 ⟨531441, 193510⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 259940⟩)
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 73105⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 147839⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 72363⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 181054⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 463382⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))))
  (.partir (.partir (.partir (.regla 18 2 ⟨13122, 1173⟩)
  (.partir (.partir (.partir (.regla 23 2 ⟨118098, 8701⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 474800⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 508015⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 159257⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 92827⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 150458⟩)))
  (.regla 21 0 ⟨59049, 52988⟩))))
  (.partir (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 3758⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 404218⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 470648⟩))))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 503863⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 254750⟩)
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 80371⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 47156⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 100965⟩)))
  (.partir (.regla 21 0 ⟨59049, 27154⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 42509⟩)
  (.partir (.regla 26 0 ⟨531441, 196624⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 263054⟩)
  .abierta)))))))
  (.regla 15 2 ⟨4374, 3751⟩)))
  (.partir (.partir (.partir (.partir (.regla 18 2 ⟨13122, 763⟩)
  (.partir (.partir (.regla 21 0 ⟨59049, 8240⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 308206⟩))
  (.regla 24 0 ⟨177147, 116897⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 374636⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 158738⟩)
  .abierta))
  (.regla 23 2 ⟨118098, 82051⟩))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 191953⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 24 11 ⟨139968, 75375⟩))
  (.partir (.partir (.partir (.regla 28 15 ⟨559872, 40383⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 26 13 ⟨279936, 110367⟩)
  (.partir .abierta
  .abierta))))
  (.partir (.regla 22 9 ⟨69984, 22887⟩)
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 187801⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.regla 20 7 ⟨34992, 14139⟩)
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 295750⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 56217⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 262535⟩)
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 268763⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 61753⟩))
  (.partir (.partir (.regla 25 9 ⟨209952, 28647⟩)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 27 11 ⟨419904, 81135⟩)
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.regla 24 0 ⟨177147, 13100⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 418231⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 484661⟩))))
  (.regla 21 0 ⟨59049, 46991⟩)))
  (.partir (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 277067⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 51851⟩)
  (.partir (.regla 26 0 ⟨531441, 210637⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 39610⟩))
  (.regla 19 0 ⟨19683, 16565⟩)))
  (.regla 16 0 ⟨6561, 5684⟩)))
  (.regla 13 0 ⟨2187, 2111⟩)))))
  (.partir (.partir (.partir (.regla 11 0 ⟨729, 86⟩)
  (.partir (.regla 13 0 ⟨2187, 676⟩)
  (.partir (.partir (.partir (.regla 18 2 ⟨13122, 1327⟩)
  (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 6656⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 408565⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 474995⟩))))
  (.regla 21 0 ⟨59049, 38399⟩))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 292312⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 53161⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 259097⟩)
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 28 15 ⟨559872, 146111⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.regla 26 13 ⟨279936, 216095⟩)))
  (.partir (.regla 24 11 ⟨139968, 41135⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 288160⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 22 9 ⟨69984, 58631⟩)))
  (.partir (.regla 20 7 ⟨34992, 14891⟩)
  (.partir (.partir (.regla 23 2 ⟨118098, 27327⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 362894⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 396109⟩))
  (.partir .abierta
  .abierta)))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 25 9 ⟨209952, 107943⟩))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 27 11 ⟨419904, 160431⟩)
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 32863⟩)
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 369122⟩))
  (.partir .abierta
  .abierta))))
  (.partir (.regla 21 0 ⟨59049, 18101⟩)
  (.partir (.partir (.partir (.regla 26 0 ⟨531441, 53579⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 80006⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 518590⟩))))))
  (.partir (.partir (.regla 21 0 ⟨59049, 10720⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 310996⟩))
  (.regla 24 0 ⟨177147, 118757⟩))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 377426⟩))
  (.partir .abierta
  .abierta))))
  (.regla 19 0 ⟨19683, 16988⟩)))
  (.regla 16 0 ⟨6561, 6248⟩)))))
  (.partir (.partir (.partir (.partir (.regla 16 0 ⟨6561, 302⟩)
  (.partir (.partir (.regla 19 0 ⟨19683, 2687⟩)
  (.partir (.regla 21 0 ⟨59049, 18793⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 320078⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 80525⟩)
  (.partir (.regla 26 0 ⟨531441, 253648⟩)
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 27 11 ⟨419904, 115119⟩)
  .abierta))
  (.partir (.regla 25 9 ⟨209952, 62631⟩)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 311774⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 99985⟩)))
  (.partir (.regla 21 0 ⟨59049, 26174⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 41774⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 461242⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 527672⟩))))))))
  (.partir (.partir (.partir (.partir (.partir (.regla 23 2 ⟨118098, 2185⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 201749⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 234964⟩)
  .abierta))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 417647⟩)))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 351217⟩))
  (.regla 24 0 ⟨177147, 145571⟩)))
  (.regla 21 0 ⟨59049, 46472⟩)))
  (.regla 18 2 ⟨13122, 8503⟩))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 338761⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 305546⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 94449⟩)))
  (.regla 20 7 ⟨34992, 24459⟩))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 26 13 ⟨279936, 155679⟩))
  (.partir (.partir (.regla 28 15 ⟨559872, 85695⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.regla 24 11 ⟨139968, 120687⟩)))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 230812⟩)
  .abierta)))
  (.regla 22 9 ⟨69984, 68199⟩))))))
  (.regla 13 0 ⟨2187, 1496⟩))
  (.partir (.partir (.regla 15 2 ⟨4374, 949⟩)
  (.partir (.partir (.partir (.partir (.partir (.partir (.regla 24 0 ⟨177147, 1985⟩)
  (.partir (.regla 26 0 ⟨531441, 135838⟩)
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 202268⟩)
  .abierta)))
  (.regla 21 0 ⟨59049, 32171⟩))
  (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 19585⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.regla 23 2 ⟨118098, 46933⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 517811⟩))))))
  (.regla 18 2 ⟨13122, 8913⟩))
  (.partir (.partir (.partir (.regla 21 0 ⟨59049, 6337⟩)
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 306065⟩))
  (.partir .abierta
  .abierta))
  (.partir (.regla 24 0 ⟨177147, 71183⟩)
  (.partir (.regla 26 0 ⟨531441, 239635⟩)
  .abierta))))
  (.partir (.partir (.regla 23 2 ⟨118098, 21099⟩)
  (.partir (.partir (.regla 26 0 ⟨531441, 90167⟩)
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 123382⟩)
  .abierta)
  (.partir .abierta
  .abierta)))))
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 15433⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 24 0 ⟨177147, 32432⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 447229⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 513659⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 297761⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))))
  (.partir (.partir (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 334090⟩))
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 300875⟩))
  (.partir .abierta
  .abierta))
  (.regla 23 2 ⟨118098, 90297⟩)))
  (.partir (.regla 21 0 ⟨59049, 16486⟩)
  (.partir (.partir (.regla 24 0 ⟨177147, 34508⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 450343⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 516773⟩))))))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 508469⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 226141⟩)
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 26 0 ⟨531441, 192926⟩)
  .abierta))
  (.partir (.partir (.regla 26 0 ⟨531441, 126496⟩)
  .abierta)
  (.regla 24 0 ⟨177147, 172904⟩))))))
  (.regla 17 9 ⟨7776, 5703⟩))
  (.partir (.partir (.regla 19 11 ⟨15552, 3759⟩)
  (.partir (.partir (.partir (.partir (.partir (.regla 26 0 ⟨531441, 12319⟩)
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.regla 24 0 ⟨177147, 30356⟩)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 444115⟩)))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 510545⟩)))))
  (.partir (.partir (.partir (.partir .abierta
  (.regla 26 0 ⟨531441, 294647⟩))
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))))))
  (.partir (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  (.regla 26 0 ⟨531441, 506393⟩)))))
  (.regla 21 13 ⟨31104, 23199⟩))
  (.partir (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta))
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))
  (.regla 23 15 ⟨62208, 46527⟩))
  (.partir (.partir (.partir (.partir .abierta
  .abierta)
  (.regla 27 19 ⟨248832, 155391⟩))
  (.partir (.partir .abierta
  .abierta)
  (.partir (.regla 29 21 ⟨497664, 217599⟩)
  .abierta)))
  (.partir (.regla 25 17 ⟨124416, 62079⟩)
  (.partir (.partir .abierta
  .abierta)
  (.partir .abierta
  .abierta)))))))))))
  (.regla 8 0 ⟨243, 236⟩))))

theorem cubre27 : cubre 36 27 arbol27 = true := by decide +kernel

theorem modulos27 :
    (abiertas 36 27 arbol27).all (fun q => q.1 == MF && decide (q.2 < MF)) = true :=
  by decide +kernel

def abiertas27 : List Nat := (abiertas 36 27 arbol27).map Prod.snd

def arbol31 : Arbol :=
  (.regla 0 5 ⟨32, 27⟩)

theorem cubre31 : cubre 36 31 arbol31 = true := by decide +kernel

theorem modulos31 :
    (abiertas 36 31 arbol31).all (fun q => q.1 == MF && decide (q.2 < MF)) = true :=
  by decide +kernel

def abiertas31 : List Nat := (abiertas 36 31 arbol31).map Prod.snd

/-- De un árbol bien comprobado a la ley: fuera de las clases abiertas hay gemelo menor. -/
theorem por_raiz {r : Nat} {A : Arbol} (hc : cubre 36 r A = true)
    (hm : (abiertas 36 r A).all (fun q => q.1 == 589824 && decide (q.2 < 589824)) = true)
    (N : Nat) (hr : N % 36 = r) (h : N % 589824 ∉ (abiertas 36 r A).map Prod.snd) :
    ∃ m, 1 ≤ m ∧ m < N ∧ Identicos N m := by
  have hN : N = 36 * (N / 36) + r := by omega
  rcases cubre_bien A 36 r hc (N / 36) with ⟨q, hq, s, hs⟩ | ⟨m, hm1, hm2, hm3⟩
  · exfalso
    apply h
    have hq' := List.all_eq_true.mp hm q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
    obtain ⟨hq1, hq2⟩ := hq'
    rw [hq1, ← hN] at hs
    have hmod : N % 589824 = q.2 := by omega
    rw [hmod]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  · rw [← hN] at hm2 hm3
    exact ⟨m, hm1, hm2, hm3⟩

/-! ## El resultado -/

/-- Los restos módulo `MF` que la campaña deja abiertos. -/
def listaAbiertas : List Nat :=
  abiertas3 ++ abiertas7 ++ abiertas15 ++ abiertas19 ++ abiertas27 ++ abiertas31

theorem cuantas_abiertas : listaAbiertas.length = 6815 := by decide +kernel

/-- Todas las clases abiertas son rebeldes (resto 3 o 7 al dividir por 12). -/
theorem abiertas_son_rebeldes :
    listaAbiertas.all (fun x => x % 12 == 3 || x % 12 == 7) = true := by decide +kernel

/-- La ley de Omar vale para todo N ≥ 2 cuyo resto módulo `MF` no está en la lista. -/
theorem ley_salvo_abiertas (N : Nat) (h2 : 2 ≤ N) (h : N % MF ∉ listaAbiertas) :
    ∃ m, 1 ≤ m ∧ m < N ∧ Identicos N m := by
  by_cases h37 : N % 12 = 3 ∨ N % 12 = 7
  · have raiz : N % 36 = 3 ∨ N % 36 = 7 ∨ N % 36 = 15 ∨ N % 36 = 19 ∨
        N % 36 = 27 ∨ N % 36 = 31 := by omega
    rcases raiz with hr | hr | hr | hr | hr | hr
    · exact por_raiz cubre3 modulos3 N hr (fun hm => h (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (hm))))))))))))
    · exact por_raiz cubre7 modulos7 N hr (fun hm => h (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm)))))))))))
    · exact por_raiz cubre15 modulos15 N hr (fun hm => h (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm)))))))))
    · exact por_raiz cubre19 modulos19 N hr (fun hm => h (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm)))))))
    · exact por_raiz cubre27 modulos27 N hr (fun hm => h (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm)))))
    · exact por_raiz cubre31 modulos31 N hr (fun hm => h (List.mem_append.mpr (Or.inr hm)))
  · exact ley_fuera_de_3_y_7 N h2 (fun e => h37 (Or.inl e)) (fun e => h37 (Or.inr e))

/-- Lo que falta, dicho exacto: Collatz equivale a la ley solo en las clases abiertas. -/
theorem collatz_iff_ley_en_abiertas :
    Collatz ↔ ∀ N, 2 ≤ N → N % MF ∈ listaAbiertas →
      ∃ m, 1 ≤ m ∧ m < N ∧ Identicos N m := by
  rw [← ley_iff_collatz]
  constructor
  · intro h N hN _
    exact h N hN
  · intro h N hN
    by_cases hab : N % MF ∈ listaAbiertas
    · exact h N hN hab
    · exact ley_salvo_abiertas N hN hab

end IgualdadIdentitaria

#print axioms IgualdadIdentitaria.cubre_bien
#print axioms IgualdadIdentitaria.ley_salvo_abiertas
#print axioms IgualdadIdentitaria.collatz_iff_ley_en_abiertas
