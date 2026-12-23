import CodexBSupervivientesDelMismoGrupo

/- Codex B · El volumen inferior sigue valiendo al fijar el punto
   de llegada. El testigo ha de llegar a él sin usar un punto
   prohibido, incluso cuando el destino no vuelve sobre sí mismo. -/
namespace CodexBPreimagenesConRelevo
open Salidas (T iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedInterior44 (respaldo puntos posicion cardinal)
open CodexBRedPorPrimerCorte (alcanza concatena comienza)
open CodexBVentanaPorCortes (visto contiene)
open CodexBSumaInversa (previo libres entrada)
open CodexBDosExpansiones (A G altura_crece signos banda positivo mono cuarta)
open CodexBCrecimientoPorRadio (afuera)
open Finset
open scoped Classical
attribute [local irreducible] T iterar QuinceMenos.pendientes

def llega (w z : ℕ) := alcanza (visto 44) w z
noncomputable def zona (z N : ℕ) := (range (N+1)).filter (fun w=>w%3≠0 ∧ llega w z)
noncomputable def borde (z N : ℕ) := previo (zona z N) \ zona z N
noncomputable def franja (z N : ℕ) := (range (2^44*N+1)).filter
  (fun w=>viajero w ∧ llega w z ∧ N<2^43*w)

variable {x y z N w : ℕ}

theorem libre (h : x∈zona z N) : x%3≠0 := (mem_filter.mp h).2.1

theorem origen (p : z%3≠0) (l : z≤N) : z∈zona z N :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),p,comienza _ _⟩

theorem visita (g : y∈borde z N) : N<y ∧ y∈puntos (franja z N) 28 := by
  obtain ⟨f,b⟩ := mem_sdiff.mp g
  obtain ⟨r,e,h⟩ := mem_biUnion.mp f
  obtain ⟨u,rfl⟩ := entrada h
  obtain ⟨t,_,d⟩ := mem_filter.mp e
  obtain ⟨a,q,j,l,c,m⟩ := respaldo u
  have r : llega y (T y) := by
    refine ⟨1,fun k hk=>?_,by rw [iterar,iterar]⟩
    rw [show k=0 by omega,iterar]
    exact ⟨a,q,16+j,by omega,c⟩
  have s : llega a z := concatena ⟨16+j+1,contiene q (by omega),m⟩ d
  have lt : N<y := by
    by_contra! n
    exact b (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le n),
      (CodexBExpansionLocal.sirve u).1,concatena r d⟩)
  refine ⟨lt,posicion.mpr ⟨a,mem_filter.mpr ⟨?_,q,s,?_⟩,j,l,c⟩⟩
  · have h1 : T y≤N := Nat.le_of_lt_succ (mem_range.mp t)
    have h2 := (CodexBSinRadioDeEncuentro.acota (16+j+1) a).1
    rw [m] at h2
    exact mem_range.mpr (Nat.lt_succ_of_le (h2.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) h1)))
  have h2 := (CodexBSinRadioDeEncuentro.acota (16+j) a).2
  rw [c] at h2
  exact lt.trans_le (h2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))))

theorem cardinal_entero (p : z%3≠0) (l : z≤N) :
    N^3 ≤ (224000* #(franja z N))^4*z^3 := by
  have d : 0<z := by omega
  have t := d.trans_le l
  have u := origen p l
  have a := afuera (fun y=>(signos y).2) altura_crece (s:=zona z N) (fun _=>libre)
  have g := single_le_sum (f:=G) (fun i _=>(signos i).2) u
  have h : (1/200:ℝ)*(1250/A z) ≤ ∑ y ∈ borde z N, G y := by
    unfold borde
    linarith only [a,g,(banda p).2.2.1]
  have c : ∑ y ∈ borde z N, G y ≤ (#(borde z N):ℝ)*(50000/A N) := by
    rw [←nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro y v
    exact (banda (libres _ _ (mem_sdiff.mp v).1)).2.2.2.trans
      (div_le_div_of_nonneg_left (by norm_num) (positivo t) (mono (visita v).1.le))
  have r := h.trans c
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (positivo d) (positivo t)] at r
  have e : #(borde z N)≤#(franja z N)*28 :=
    (card_le_card (fun _ v=>(visita v).2)).trans (cardinal _ _)
  have b : (#(borde z N):ℝ)≤(#(franja z N):ℝ)*28 := by exact_mod_cast e
  have v : A N ≤ 224000*(#(franja z N):ℝ)*A z := by
    linarith only [r,mul_le_mul_of_nonneg_right b (positivo d).le]
  have y := pow_le_pow_left₀ (CodexBDosExpansiones.no_negativo _) v 4
  rw [cuarta,mul_pow,cuarta] at y
  exact_mod_cast y

theorem pertenece (u : w∈franja z N) :
    viajero w ∧ llega w z ∧ N<2^43*w ∧ w≤2^44*N := by
  obtain ⟨h,p,g,l⟩ := mem_filter.mp u
  exact ⟨p,g,l,Nat.le_of_lt_succ (mem_range.mp h)⟩

end CodexBPreimagenesConRelevo
#print axioms CodexBPreimagenesConRelevo.visita
#print axioms CodexBPreimagenesConRelevo.cardinal_entero
#print axioms CodexBPreimagenesConRelevo.pertenece
