import CodexBRedInterior44

/- Codex B · Aun suprimiendo todas las fechas 0 a 15, cualquier
   conjunto finito de viajeros tiene una frontera proporcional
   a su tamaño. El número de vecinos a radio n crece al menos
   como (13/10)^n. -/
namespace CodexBCrecimientoPorRadio
open CodexBRedInterior44
open CodexBSumaInversa (previo crece libres suma total)
open CodexBDosExpansiones (F signos pasos_crecen banda)
open CodexBRedConRelevos (grupo)
open CodexBEncuentroDieciseis (viajero)
open CodexBCadenaDeRelevos (cadena concatena una)
open Finset
attribute [local irreducible] Salidas.T Salidas.iterar QuinceMenos.pendientes
variable {s r : Finset ℕ} {q : ℝ} {V : ℕ → ℝ} {n x y : ℕ}

theorem afuera (v : ∀ x, 0≤V x) (e : crece V q) (a : ∀ z∈s, z%3≠0) :
    (q-1)*(∑ z ∈ s, V z) ≤ ∑ y ∈ previo s \ s, V y := by
  have g : previo s ⊆ s ∪ (previo s \ s) := by
    intro z h
    by_cases u : z∈s
    · exact mem_union.mpr (Or.inl u)
    exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨h,u⟩))
  have l := (suma e a).trans (sum_le_sum_of_subset_of_nonneg g (fun x _ _=>v x))
  rw [sum_union disjoint_sdiff] at l
  linarith only [l]

noncomputable def masa (s : Finset ℕ) := ∑ z ∈ muestra s, F z
noncomputable def bola (s : Finset ℕ) : ℕ → Finset ℕ
  | 0 => s
  | n+1 => cerca (bola s n)

theorem piso (p : origenes s) : 250*(#s:ℝ)≤masa s := by
  have l : (#s:ℝ)≤(#(muestra s):ℝ) := by exact_mod_cast (tamano p).1
  have t : ∑ _z ∈ muestra s, (250:ℝ) ≤ masa s :=
    sum_le_sum (fun z h=>(banda (positivo p z h)).1)
  rw [sum_const,nsmul_eq_mul] at t
  linarith only [t,l]

theorem techo (a : ∀ z∈r, z%3≠0) : ∑ z ∈ r, F z ≤ 1000*(#r:ℝ) := by
  have u := sum_le_card_nsmul r F 1000 (fun z h=>(banda (a z h)).2.1)
  rwa [nsmul_eq_mul,mul_comm] at u

theorem frontera (p : origenes s) : 3* #s ≤ 1120* #(cerca s \ s) := by
  have h := afuera (fun x=>(signos x).1) pasos_crecen (positivo p)
  let R := previo (muestra s) \ muestra s
  have g : ∀ z∈R, z%3≠0 := fun _ b=>libres _ _ (mem_sdiff.mp b).1
  have e : #R≤#(cerca s \ s)*28 := (card_le_card (sueltos p)).trans (cardinal _ _)
  have f : (#R:ℝ) ≤ (#(cerca s \ s):ℝ)*28 := by exact_mod_cast e
  have d : (13/10-1)*masa s ≤ 1000*(#R:ℝ) := h.trans (techo g)
  have t : (3:ℝ)*(#s:ℝ)≤1120*(#(cerca s \ s):ℝ) := by linarith only [piso p,d,f]
  exact_mod_cast t

theorem bola_origen (p : origenes s) (n : ℕ) : origenes (bola s n) := by
  cases n with
  | zero => exact p
  | succ n => exact vecinos _

theorem factor (p : origenes s) : (13/10)*masa s ≤ masa (cerca s) :=
  total (fun x=>(signos x).1) pasos_crecen (positivo p) (amplia p)

theorem eleva (p : origenes s) (n : ℕ) : (13/10)^n*masa s≤masa (bola s n) := by
  induction n with
  | zero => rw [pow_zero,one_mul,bola]
  | succ n ih =>
    rw [pow_succ',mul_assoc,bola]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (factor (bola_origen p n))

theorem radio (p : origenes s) (n : ℕ) :
    (13/10:ℝ)^n*(#s:ℝ) ≤ 116*(#(bola s n):ℝ) := by
  have f := bola_origen p n
  have u : (13/10:ℝ)^n*(250*(#s:ℝ))≤1000*(#(muestra (bola s n)):ℝ) :=
    ((mul_le_mul_of_nonneg_left (piso p) (by positivity)).trans (eleva p n)).trans
      (techo (positivo f))
  have l : (#(muestra (bola s n)):ℝ) ≤ (#(bola s n):ℝ)*29 := by exact_mod_cast (tamano f).2
  linarith only [l,u]

theorem entero (p : origenes s) (n : ℕ) : 13^n* #s≤116*10^n* #(bola s n) := by
  have g := radio p n
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_right_comm] at g
  exact_mod_cast g

theorem camino (g : y∈bola {x} n) : grupo tramo x y ∧ cadena 44 n x y := by
  induction n generalizing y with
  | zero =>
    rw [bola,mem_singleton] at g
    subst y
    exact ⟨.refl _,rfl⟩
  | succ n ih =>
    rw [bola,vecino] at g
    obtain ⟨w,f,h⟩ := g
    obtain ⟨a,b⟩ := ih f
    refine ⟨.trans _ _ _ a (.rel _ _ h),concatena b (una ?_)⟩
    obtain ⟨p,q,i,j,c,d,e⟩ := h
    exact ⟨p,q,i,c.2,j,d.2,e⟩

theorem uno (p : viajero x) (n : ℕ) :
    13^n≤116*10^n* #(bola {x} n) ∧
      ∀ y∈bola {x} n, viajero y ∧ grupo tramo x y ∧ cadena 44 n x y := by
  have t : origenes {x} := fun _ h=>(mem_singleton.mp h).symm ▸ p
  exact ⟨by simpa using entero t n,fun _ g=>⟨bola_origen t n _ g,camino g⟩⟩

end CodexBCrecimientoPorRadio
#print axioms CodexBCrecimientoPorRadio.frontera
#print axioms CodexBCrecimientoPorRadio.radio
#print axioms CodexBCrecimientoPorRadio.entero
#print axioms CodexBCrecimientoPorRadio.uno
