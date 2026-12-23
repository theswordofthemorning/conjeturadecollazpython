import CodexBMargenDeDiez

/- Codex B · El paso 298 es exacto, incluso si se prescriben
   ambos extremos de la lista y se protegen todos los viajeros. -/
namespace CodexBExactamenteDoscientosNoventaYOcho
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (Padre P traslada)
open CodexBNudoDeV (En origen)
open CodexBCadenasDeVeintisiete (pasa PadreW ultimo)
open CodexBListaProtegida (protegida lee)
open CodexBCincoNiveles (bloqueo entrada admite limitada)
open CodexBListasDeCincoNiveles (posible subfamilia)
open CodexBOnceCruces (once)
open CodexBMargenDeDiez (alta arriba triple diez)
set_option maxRecDepth 58000
set_option maxHeartbeats 13000000

def alto : PadreW := ⟨327679,by unfold Padre;decide +kernel⟩
theorem datos : peso 16 alto.val=16 ∧ bloqueo alto.val=0 ∧ entrada alto.val=4 := by
  decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes
set_option maxRecDepth 4800
set_option maxHeartbeats 1700000
variable {x y n : ℕ} {r s : PadreW} {K L : List PadreW}

theorem prefijo (a : pasa L y x) (l : n≤L.length) : ∃ z, pasa (L.take n) y z := by
  induction L generalizing n y with
  | nil => exact ⟨y,by simp [pasa]⟩
  | cons s L ih =>
    cases n with
    | zero => exact ⟨y,rfl⟩
    | succ n =>
      obtain ⟨u,c,p,d⟩ := a
      obtain ⟨z,e⟩ := ih d (n:=n) (by simpa using l)
      exact ⟨z,u,c,p,e⟩

theorem baja (a : pasa L y x) (l : 11≤L.length) : iterar 298 y < y := by
  obtain ⟨z,p⟩ := prefijo a l
  exact once p (by rw [List.length_take,min_eq_left l])

theorem repite (r : PadreW) (n : ℕ) (p : posible alto K) :
    posible r (alto :: (List.replicate n alto ++ K)) := by
  induction n generalizing r with
  | zero => exact ⟨by rw [admite,datos.2.2];exact limitada _,by simpa using p⟩
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ⟨by rw [admite,datos.2.2];exact limitada _,ih alto⟩

def lista (s : PadreW) := List.replicate 10 alto ++ [s]
theorem once_altos (r s : PadreW) : posible r (lista s) := by
  exact repite r 9 (K:=[s]) ⟨by rw [admite,datos.2.1];exact Nat.zero_le _,True.intro⟩

def primera (y : ℕ) := arriba 297 y ∧ iterar 298 y<y
theorem ajustada (p : pasa (lista s) y x) : primera y := by
  refine ⟨diez (d:=27) (L:=[s]) datos.1 p ?_,once p rfl⟩
  intro z e a
  obtain ⟨w,_,f,_⟩ := a
  exact triple f (by rw [origen e,traslada _ le_rfl,datos.1])

set_option exponentiation.threshold 512
theorem ambos (r s : PadreW) :
    ∃ i<2^309*27, ∃ j<3^190*2^12, ∀ n,
      let y := P r.val (i+2^309*27*n)
      let x := P s.val (j+3^190*2^12*n)
      protegida (lista s) y x ∧ primera y := by
  obtain ⟨i,h,j,t,f⟩ := (subfamilia r (lista s)).mpr (once_altos r s)
  exact ⟨i,h,j,t,fun n=>⟨f n,ajustada (lee (f n)).1.1⟩⟩

end CodexBExactamenteDoscientosNoventaYOcho
#print axioms CodexBExactamenteDoscientosNoventaYOcho.datos
#print axioms CodexBExactamenteDoscientosNoventaYOcho.baja
#print axioms CodexBExactamenteDoscientosNoventaYOcho.ajustada
#print axioms CodexBExactamenteDoscientosNoventaYOcho.ambos
