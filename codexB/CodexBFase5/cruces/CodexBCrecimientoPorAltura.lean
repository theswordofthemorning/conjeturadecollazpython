import CodexBCrecimientoPorRadio

/- Codex B · El exponente se refiere aquí al valor de los viajeros.
   El argumento usa una suma sobre un conjunto finito. No necesita
   decidir si una órbita acaba en un ciclo o si el árbol se repite. -/
namespace CodexBCrecimientoPorAltura
open Salidas (T iterar)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedConRelevos (grupo compara lleva)
open CodexBExpansionLocal (bueno sirve)
open CodexBRedInterior44 (tramo respaldo puntos posicion cardinal)
open CodexBSumaInversa (previo libres entrada)
open CodexBDosExpansiones (A G altura_crece signos banda positivo mono cuarta)
open CodexBCrecimientoPorRadio (afuera)
open Finset
open scoped Classical
attribute [local irreducible] T iterar QuinceMenos.pendientes

noncomputable def zona (x N : ℕ) := (range (N+1)).filter (lleva tramo x)
noncomputable def borde (x N : ℕ) := previo (zona x N) \ zona x N
noncomputable def franja (x N : ℕ) := (range (2^44*N+1)).filter
  (fun w=>viajero w ∧ grupo tramo x w ∧ N<2^43*w)

variable {x y z N w : ℕ}

theorem libre (h : z∈zona x N) : z%3≠0 := by
  obtain ⟨_,_,_,p,i,⟨l,_⟩,rfl⟩ := mem_filter.mp h
  exact CodexBUmbralDeVentanas.despues p (by omega)

theorem origen (p : viajero x) (l : iterar 16 x≤N) : iterar 16 x∈zona x N :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),x,.refl _,p,16,⟨le_rfl,by decide⟩,rfl⟩

theorem visita (g : y∈borde x N) : N<y ∧ y∈puntos (franja x N) 28 := by
  obtain ⟨f,b⟩ := mem_sdiff.mp g
  obtain ⟨z,e,h⟩ := mem_biUnion.mp f
  obtain ⟨u,rfl⟩ := entrada h
  obtain ⟨t,w,r,p,i,v,d⟩ := mem_filter.mp e
  obtain ⟨a,q,j,l,c,m⟩ := respaldo u
  have k : compara tramo w a :=
    ⟨p,q,i,16+j+1,v,⟨by omega,by omega⟩,d.trans m.symm⟩
  have s : grupo tramo x a := .trans _ _ _ r (.rel _ _ k)
  have lt : N<y := by
    by_contra! n
    exact b (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le n),a,s,q,
      16+j,⟨by omega,by omega⟩,c⟩)
  refine ⟨lt,posicion.mpr ⟨a,mem_filter.mpr ⟨?_,q,s,?_⟩,j,l,c⟩⟩
  · have h1 : T y≤N := Nat.le_of_lt_succ (mem_range.mp t)
    have h2 := (CodexBSinRadioDeEncuentro.acota (16+j+1) a).1
    rw [m] at h2
    exact mem_range.mpr (Nat.lt_succ_of_le (h2.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) h1)))
  have h2 := (CodexBSinRadioDeEncuentro.acota (16+j) a).2
  rw [c] at h2
  exact lt.trans_le (h2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))))

theorem acota (x N : ℕ) : #(borde x N)≤#(franja x N)*28 :=
  (card_le_card (fun _ g=>(visita g).2)).trans (cardinal _ _)

theorem superior (x N : ℕ) :
    ∑ y ∈ borde x N, G y ≤ (#(borde x N):ℝ)*(50000/A N) := by
  by_cases h : N=0
  · have t : borde x N = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro y g
      obtain ⟨z,f,_⟩ := mem_biUnion.mp (mem_sdiff.mp g).1
      have := libre f
      have := mem_range.mp (mem_filter.mp f).1
      omega
    simp [t]
  rw [←nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro y g
  have d := libres _ _ (mem_sdiff.mp g).1
  exact (banda d).2.2.2.trans (div_le_div_of_nonneg_left (by norm_num)
    (positivo (by omega)) (mono (visita g).1.le))

theorem inferior (u : z∈zona x N) :
    (1/200:ℝ)*(1250/A z) ≤ ∑ y ∈ borde x N, G y := by
  have a := afuera (fun y=>(signos y).2) altura_crece (s:=zona x N) (fun _=>libre)
  have t := single_le_sum (f:=G) (fun i _=>(signos i).2) u
  have g := (banda (libre u)).2.2.1
  unfold borde
  linarith only [a,t,g]

theorem crece (u : z∈zona x N) :
    A N ≤ 224000*(#(franja x N):ℝ)*A z := by
  have d : 0<z := by have := libre u;omega
  have t : 0<N := by have := mem_range.mp (mem_filter.mp u).1;omega
  have h := (inferior u).trans (superior x N)
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (positivo d) (positivo t)] at h
  have b : (#(borde x N):ℝ)≤(#(franja x N):ℝ)*28 := by exact_mod_cast acota x N
  linarith only [h,mul_le_mul_of_nonneg_right b (positivo d).le]

theorem cardinal_entero (p : viajero x) (l : iterar 16 x≤N) :
    N^3 ≤ (224000* #(franja x N))^4*(iterar 16 x)^3 := by
  have t := pow_le_pow_left₀ (CodexBDosExpansiones.no_negativo _)
    (crece (origen p l)) 4
  rw [cuarta,mul_pow,cuarta] at t
  exact_mod_cast t

theorem pertenece (u : w∈franja x N) :
    viajero w ∧ CodexBRedDePlazo.grupo 44 x w ∧ N<2^43*w ∧ w≤2^44*N := by
  obtain ⟨h,p,g,l⟩ := mem_filter.mp u
  exact ⟨p,CodexBRedInterior44.incluye g,l,Nat.le_of_lt_succ (mem_range.mp h)⟩

end CodexBCrecimientoPorAltura
#print axioms CodexBCrecimientoPorAltura.visita
#print axioms CodexBCrecimientoPorAltura.inferior
#print axioms CodexBCrecimientoPorAltura.crece
#print axioms CodexBCrecimientoPorAltura.cardinal_entero
#print axioms CodexBCrecimientoPorAltura.pertenece
