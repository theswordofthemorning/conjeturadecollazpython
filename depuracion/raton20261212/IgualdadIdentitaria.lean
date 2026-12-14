/-
  Fase 2 «Ratón con Collatz» · 12-12-2026
  Igualdad identitaria (piso 2), demostrada para todo par de naturales.

  Mapa clásico sobre los naturales: paso n = n/2 si n es par, 3n+1 si n es impar.
  Cada aplicación cuenta un paso. `camino k n` es el número al que llega n tras k pasos.
  Solo Lean 4 base, sin Mathlib: se comprueba con `lean IgualdadIdentitaria.lean`.

  La reducción de la última sección ya estaba formalizada con el atajo T en
  depuracion/revision20261210/VicunasCoberturaUniversal.lean (Vicuñas). Aquí se
  rehace de forma independiente con el mapa clásico y en el lenguaje de la
  igualdad identitaria.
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

end IgualdadIdentitaria

#print axioms IgualdadIdentitaria.misma_agua
#print axioms IgualdadIdentitaria.identicos_trans
#print axioms IgualdadIdentitaria.mismo_destino
#print axioms IgualdadIdentitaria.ningun_efecto_distinto
#print axioms IgualdadIdentitaria.identicos_iff_mismos_efectos
#print axioms IgualdadIdentitaria.veintisiete_y_221_juntos
#print axioms IgualdadIdentitaria.ley_iff_collatz
#print axioms IgualdadIdentitaria.ley_fuera_de_3_y_7
#print axioms IgualdadIdentitaria.collatz_iff_ley_en_3_y_7

/-! ## La pregunta de Omar sobre la base X

La campaña de clases residuales copia sólo el bloque anterior.
Aquí B puede ser un intervalo inicial o la unión de familias de referencia.
-/

namespace BaseX
open IgualdadIdentitaria

def ReduccionFuera (B : Nat → Prop) : Prop :=
  ∀ n, 1 ≤ n → ¬ B n → ∃ m, 1 ≤ m ∧ m < n ∧ Identicos n m

def RepresentadaEn (B : Nat → Prop) : Prop :=
  ∀ n, 1 ≤ n → ∃ r, 1 ≤ r ∧ r ≤ n ∧ B r ∧ Identicos n r

def BaseVerificada (B : Nat → Prop) : Prop :=
  ∀ r, 1 ≤ r → B r → LlegaA1 r

/-- Al encadenar gemelos menores se alcanza un representante de la base. -/
theorem reduccion_iff_representada (B : Nat → Prop) :
    ReduccionFuera B ↔ RepresentadaEn B := by
  constructor
  · intro h n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases hb : B n
      · exact ⟨n, hn, Nat.le_refl _, hb, identicos_refl n⟩
      obtain ⟨m, hm, hmn, hnm⟩ := h n hn hb
      obtain ⟨r, hr, hrm, hbr, hmr⟩ := ih m hmn hm
      exact ⟨r, hr, by omega, hbr, identicos_trans hnm hmr⟩
  · intro h n hn hb
    obtain ⟨r, hr, hrn, hbr, hnr⟩ := h n hn
    have hne : r ≠ n := by
      intro heq
      exact hb (heq ▸ hbr)
    exact ⟨r, hr, by omega, hnr⟩

/-- Basta verificar los miembros positivos de una base que contiene al 1,
siempre que se haya probado la reducción fuera de ella. -/
theorem collatz_iff_base {B : Nat → Prop} (h1 : B 1) :
    Collatz ↔ ReduccionFuera B ∧ BaseVerificada B := by
  constructor
  · intro h
    refine ⟨?_, fun r hr _ => h r hr⟩
    intro n hn hb
    have hne : n ≠ 1 := by
      intro heq
      exact hb (heq.symm ▸ h1)
    exact ⟨1, by decide, by omega, (llega_a_1_iff n).mp (h n hn)⟩
  · rintro ⟨hred, hver⟩ n hn
    obtain ⟨r, hr, _, hbr, hnr⟩ := (reduccion_iff_representada B).mp hred n hn
    exact (mismo_destino hnr).mpr (hver r hr hbr)

theorem collatz_iff_umbral (X : Nat) (hX : 1 ≤ X) :
    Collatz ↔ (∀ n, X < n → ∃ m, 1 ≤ m ∧ m < n ∧ Identicos n m) ∧
      (∀ r, 1 ≤ r → r ≤ X → LlegaA1 r) := by
  rw [collatz_iff_base (B := fun n => n ≤ X) hX]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h n hn => h n (by omega) (by omega), fun h n _ hn => h n (by omega)⟩

theorem encuentro_siete_tres :
    camino 10 7 = 10 ∧ camino 1 3 = 10 ∧ camino 11 7 = 5 ∧
    (List.range 11).map (fun i => camino i 7) = [7,22,11,34,17,52,26,13,40,20,10] ∧
    (List.range 9).map (fun j => camino j 3) = [3,10,5,16,8,4,2,1,4] ∧
    ((List.range 17).map (fun i => camino i 7)).filter (fun x => x % 6 == 4) =
      [22,34,52,40,10,16,4] := by
  decide +kernel

end BaseX

#print axioms BaseX.reduccion_iff_representada
#print axioms BaseX.collatz_iff_base
#print axioms BaseX.collatz_iff_umbral
#print axioms BaseX.encuentro_siete_tres
