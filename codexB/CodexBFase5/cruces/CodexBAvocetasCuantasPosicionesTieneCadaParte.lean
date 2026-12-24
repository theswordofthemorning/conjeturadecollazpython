import CodexBAvocetasTodasLasPosiciones

/- Codex B · R1014 · Avocetas. A cada exponente le corresponde un solo índice de peso uno. Los otros grupos son traslaciones de seis distancias distintas. -/
namespace CodexBAvocetasCuantasPosicionesTieneCadaParte
variable {a b c d e i j k l n r s t u v w x y z : ℕ}
open Finset
open CodexBAvocetasUnImparCadaDosPisos (Bajo cuadrado)
open CodexBAvocetasLasDocePosiciones (Seis)
open CodexBAvocetasTodasLasPosiciones (Fuera Resto posicion)

def bajo (k r : ℕ) := (4^(k+1)-4^r)/3
def bajos (k : ℕ) := (range (k+1)).image (bajo k)

theorem uno (n : ℕ) : 4^n%3=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ];omega

theorem calcula (h : r≤k) : 3*bajo k r+4^r=4^(k+1) := by
  have a := uno (k+1)
  have b := uno r
  have c := Nat.pow_le_pow_right (by decide : 0<4) (show r≤k+1 by omega)
  unfold bajo
  omega

theorem lista : i∈bajos k ↔ Bajo k i := by
  simp only [bajos,mem_image,mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨r,l,rfl⟩
    exact ⟨r,l,calcula l⟩
  rintro ⟨r,l,p⟩
  exact ⟨r,l,by have := calcula l;omega⟩

theorem cuenta (k : ℕ) : (bajos k).card=k+1 := by
  unfold bajos
  rw [card_image_of_injOn,card_range]
  intro r hr s hs e
  have u := calcula (k:=k) (r:=r) (by simpa using hr)
  have v := calcula (k:=k) (r:=s) (by simpa using hs)
  have h : 4^r=4^s := by omega
  exact (Nat.pow_right_injective (by decide : 2≤4)) h

def seis (n : ℕ) : Finset ℕ := {n-1,n-3,n-4,n-11,n-12,n-16}

theorem incluye (v : 16≤n) : i∈seis n ↔ Seis n i := by
  simp only [seis,Seis,mem_insert,mem_singleton]
  omega

theorem cantidad (v : 16≤n) : (seis n).card=6 := by
  unfold seis
  repeat rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega)]
  rfl

end CodexBAvocetasCuantasPosicionesTieneCadaParte
#print axioms CodexBAvocetasCuantasPosicionesTieneCadaParte.uno
#print axioms CodexBAvocetasCuantasPosicionesTieneCadaParte.calcula
#print axioms CodexBAvocetasCuantasPosicionesTieneCadaParte.lista
#print axioms CodexBAvocetasCuantasPosicionesTieneCadaParte.cuenta
#print axioms CodexBAvocetasCuantasPosicionesTieneCadaParte.incluye
#print axioms CodexBAvocetasCuantasPosicionesTieneCadaParte.cantidad
