/- La consulta al vecino se hace en una fuente con un lazo ya certificado. -/
import VecinasLazo
import DosPrecios
import ClaseFuente

namespace LazoFuente
open Salidas Copa VecinasLazo EmparejarFuente CadenaFuente
open TerminalesHuella FuenteTerminal PrecioMinimo
variable {q n Y x : Nat}

def Datos (q : Nat) :=
  let s := 4*q-1
  let c := 6*q-1
  Fuente (q/4) s ∧ Par s s ∧ Circular s ∧ Primero c s ∧
    T s=c ∧ T (s-1)<s-1 ∧ BajaCinco s ∧
    iterar 4 s=27*(q/4)+20 ∧ iterar 4 (s-1)=3*(q/4)+2

theorem localiza (r : q%72=11 ∨ q%72=59 ∨ q%24=19) : Datos q := by
  let n := q/4
  have b : DosPrecios.Buena n := by unfold n DosPrecios.Buena; omega
  have t : Terminal (16*n+11) := (clase (by omega)).mpr
    (Or.inr ⟨by unfold DosPrecios.Buena at b; omega,_,marca n,by omega⟩)
  have g : ¬Terminal (18*n+13) := by
    intro he
    have := (clase (by omega)).mp he
    unfold n at *
    omega
  have f : Fuente n (16*n+11) := ⟨mismo _,t⟩
  have d := DosPrecios.izquierda g b
  have u : Par (16*n+11) (16*n+11) := ⟨n,f,d⟩
  have a : 4*q-1=16*n+11 := by unfold n; omega
  have h : 6*q-1=24*n+16+1 := by unfold n; omega
  have w := cinco (q:=q) (by omega) (by omega)
  change Fuente n (4*q-1) ∧ Par (4*q-1) (4*q-1) ∧ Circular (4*q-1) ∧
    Primero (6*q-1) (4*q-1) ∧ T (4*q-1)=6*q-1 ∧ T (4*q-1-1)<4*q-1-1 ∧
    BajaCinco (4*q-1) ∧ iterar 4 (4*q-1)=27*n+20 ∧ iterar 4 (4*q-1-1)=3*n+2
  rw [show 4*q-1-1=4*q-2 by omega]
  refine ⟨by rwa [a],by rwa [a],by rw [a]; exact ⟨0,CadenaFuente.uno u⟩,
    by rw [h,a]; exact (exacto (by omega)).mpr d,
    paso _ (by omega),w.2.2.2.2.1,w.2.2.2.2.2,?_,?_⟩
  · rw [w.2.1]; unfold n; omega
  · rw [w.1]; unfold n; omega

theorem restringir : UnaClase.Todas ↔ ∀ q, q%12=11 → Par (4*q-1) (4*q-1) →
    Junta (4*q-2) (4*q-1) := by
  refine ⟨fun t q r _ => original.mp t q r,fun h => tres.1.mpr ?_⟩
  exact fun q r => h q (by omega) (localiza (Or.inl r)).2.1

theorem separada (p : 0<x) (f : ¬Junta x 1) (e : 517*(x+1)≤1536*Y) :
    ∃ q, q%24=19 ∧ Y≤q ∧ q≤384*Y ∧ Datos q ∧
      ¬(Junta x (4*q-2) ↔ Junta x (4*q-1)) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x%2=0
    · have a : Junta x (x/2) := ⟨1,0,paso (x/2) (by omega)⟩
      obtain ⟨q,r,l,u,d,t⟩ := ih (x/2) (by omega) (by omega)
        (fun b => f (TresUnos.trans a b)) (by omega)
      have w (z : Nat) : Junta (x/2) z ↔ Junta x z :=
        ⟨TresUnos.trans a,TresUnos.trans (SaltoTrece.vuelta a)⟩
      rw [w,w] at t
      exact ⟨q,r,l,u,d,t⟩
    · have g : 2*((x+1)/2)-1=x := by omega
      have v := mismaClase (a:=(x+1)/2) (Y:=Y) (by omega) (by omega) (by rwa [g])
      rw [g] at v
      obtain ⟨q,r,l,u,t⟩ := v
      exact ⟨q,r,l,u,localiza (Or.inr (Or.inr r)),t⟩

def BandaVecinas (Y : Nat) :=
  ∀ q, q%24=19 → Y≤q → q≤384*Y → Junta (4*q-2) (4*q-1)

theorem cubre (z : BandaVecinas Y) (p : 0<x) (e : 517*(x+1)≤1536*Y) : Llega x := by
  suffices t : Junta x 1 from (Copa.mismo_fin t).mpr ⟨0,rfl⟩
  apply Classical.byContradiction
  intro h
  obtain ⟨q,r,l,u,_,f⟩ := separada p h e
  have a := z q r l u
  exact f ⟨fun j => TresUnos.trans j a,fun j => TresUnos.trans j (SaltoTrece.vuelta a)⟩

theorem bandas : UnaClase.Todas ↔ ∀ K, ∃ Y, K≤Y ∧ BandaVecinas Y := by
  refine ⟨fun t K => ⟨K,Nat.le_refl _, fun q r _ _ => tres.2.2.mp t q r⟩,?_⟩
  intro h x p
  obtain ⟨Y,l,z⟩ := h x
  exact cubre z p (by omega)

#print axioms localiza
#print axioms restringir
#print axioms separada
#print axioms cubre
#print axioms bandas
end LazoFuente
