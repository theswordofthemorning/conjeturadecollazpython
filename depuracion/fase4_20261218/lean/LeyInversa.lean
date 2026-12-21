import VentajaInversa
import Mayoria

/- Criterio por la máxima ventaja al añadir un paso al reloj inverso.
   Se consideran todos los destinos mayores que dos, o bien el test
   finito equivalente en los orígenes. -/
namespace LeyInversa
open Salidas Reinicios Cota PrecioCamino PrecioInverso VentajaInversa
open PrimeraAfin IgualdadIdentitaria
variable {x y z d i j k a b R q : ℕ}

theorem desfase (inj : Function.Injective (fun i => iterar i x))
    (e : iterar a z=iterar b x) (f : iterar i z=iterar j x) :
    b+i=j+a := by
  apply inj
  change iterar (b+i) x=iterar (j+a) x
  rw [Salidas.sumar,Salidas.sumar,←e,←f,←Salidas.sumar,←Salidas.sumar,add_comm a i]

theorem tarde (inj : Function.Injective (fun i => iterar i x)) (R : ℕ) :
    ∃ k, ∀ z<R, ∀ a b, iterar a z=iterar b x → b≤a+k := by
  induction R with
  | zero => exact ⟨0,by intro z hz;omega⟩
  | succ R ih =>
    obtain ⟨k,h⟩ := ih
    by_cases u : ∃ i j, iterar i R=iterar j x
    · obtain ⟨i,j,f⟩ := u
      refine ⟨k+j,?_⟩
      intro z hz a b e
      rcases Nat.lt_or_eq_of_le (show z≤R by omega) with v|v
      · have g := h z v a b e
        omega
      · subst z
        have g := desfase inj e f
        omega
    · refine ⟨k,?_⟩
      intro z hz a b e
      have v : z≠R := fun w => u ⟨a,b,w ▸ e⟩
      exact h z (by omega) a b e

theorem sin_fuga (c : Cierre) (hx : x%2=1) (u : ∀ i, 3 ≤ iterar i x) : False := by
  have inj := inyectiva c u
  let r := 2*(3*x+1)
  let L := 32^(9280*r)
  obtain ⟨k,h⟩ := tarde inj L
  obtain ⟨d,v⟩ := c (4*(3*x+1)*(k+1)) (by positivity)
  let y := iterar (d+(k+1)) x
  have hy : 3≤y := u _
  obtain ⟨z,e,f⟩ := logrado d y
  have hz : 0<z := by
    by_contra! g
    rw [show z=0 by omega,Precision.cero] at e
    omega
  have p : Inicial d z := by
    intro i hi g
    apply sin_ciclo c (show 0<d-i by omega) hy
    rw [←e,←g,←Salidas.sumar,show i+(d-i)=d by omega,g]
  have altos (i : ℕ) (hi : i<d) : L ≤ iterar i z := by
    by_contra! a
    have t := h _ a (d-i) (d+(k+1))
      (by rw [←Salidas.sumar,show i+(d-i)=d by omega];exact e)
    omega
  apply fuerza hx (show 0<k+1 by omega) (y:=y) rfl hy v
  have g := alta p hz r altos
  rw [e,←f] at g
  exact g

theorem alcanza (c : Cierre) (x : ℕ) (hx : 0<x) : Mayoria.Llega x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases a : x%2=0
    · obtain ⟨i,e⟩ := ih (x/2) (by omega) (by omega)
      exact ⟨i+1,by rw [iterar,T,ite_eq_left a];exact e⟩
    by_contra no
    apply sin_fuga c (show x%2=1 by omega)
    intro i
    have p := BasesPadres.positivo i x hx
    have b : iterar i x≠1 := fun e => no ⟨i,e⟩
    have g : iterar i x≠2 := by
      intro h
      exact no ⟨i+1,by rw [Salidas.sumar,h];rfl⟩
    omega

theorem comun (c : Collatz) (q : ℕ) :
    ∃ d, ∀ x<q, 0<x → ∀ i≥d, iterar i x≤2 := by
  induction q with
  | zero => exact ⟨0,by intro x hx;omega⟩
  | succ q ih =>
    obtain ⟨d,h⟩ := ih
    by_cases hq : 0<q
    · obtain ⟨i,e⟩ := c q hq
      have g : Mayoria.Llega q := by
        obtain ⟨l,b|b⟩ := ColaCeros.abreviado i q
        · exact ⟨l,b.trans e⟩
        · omega
      obtain ⟨j,b⟩ := g
      refine ⟨d+j,?_⟩
      intro x hx px k hk
      rcases Nat.lt_or_eq_of_le (show x≤q by omega) with f|f
      · exact h x f px k (by omega)
      · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show j≤k by omega)
        rw [f,Salidas.sumar,b]
        have z := Mayoria.alterna a
        omega
    · exact ⟨d,by intro x hx px;omega⟩

theorem ley : Collatz ↔ Cierre := by
  constructor
  · intro c q _
    obtain ⟨d,h⟩ := comun c q
    refine ⟨d,finito.mpr ?_⟩
    intro x hx _ b g
    have v := h x (by omega) (by omega) (d+1) (by omega)
    omega
  · intro h x hx
    obtain ⟨i,f⟩ := alcanza h x hx
    exact (llega_a_1_iff x).mpr (QuinceMenos.encuentro (i:=i) (j:=0) f)

theorem prueba_finita :
    LeyDeOmar ↔ ∀ q, 0<q → ∃ d, Local d q := by
  rw [show LeyDeOmar ↔ Collatz from ⟨ley_implica_collatz,collatz_implica_ley⟩,ley]
  simp only [Cierre,finito]

end LeyInversa
#print axioms LeyInversa.tarde
#print axioms LeyInversa.sin_fuga
#print axioms LeyInversa.ley
#print axioms LeyInversa.prueba_finita
