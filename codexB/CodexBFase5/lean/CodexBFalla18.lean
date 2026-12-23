import CodexBOptimo18

/- Codex B · Destinos concretos que faltan en el último plazo
   insuficiente desde 65535 y 524287. Se extienden por congruencia. -/
namespace CodexBFalla18
open Salidas Reinicios CodexBResiduoTrazo CodexBTrazo CodexBCorreccion
open CodexBDosPosiciones CodexBArco CodexBHuecoDieciocho
variable {r x y : ℕ}

def Falta (r y : ℕ) := ∀ x, x%589824=r → peso 238976 x=18 → iterar 238976 x≠y

theorem falla (l : r<589824) (g : peso 16 r=16)
    (f : 2^238960*y ≡ 93494368+9*iterar 16 r [MOD 3^20]) : Falta r y := by
  intro x u t e
  have p : Trazo (16+238960) 18 x y := ⟨e,t⟩
  obtain ⟨q,b⟩ := corta p
  obtain ⟨z,m⟩ := expresa (J:=16) (K:=2) l u
  rw [g] at z m
  rw [z] at b
  rw [show peso 238960 (iterar 16 x)=2 by omega] at q
  obtain ⟨c,h,v⟩ := ajusta q
  obtain ⟨j,a,i,k,rfl⟩ := dos.mp h
  have s : 3^2*iterar 16 x ≡ 9*iterar 16 r [MOD 3^20] := m.mul_left' 9
  rw [v] at f
  exact falta ⟨j,a,i,k,Nat.ModEq.add_right_cancel s f⟩

theorem comprueba (l : r<589824) (g : peso 16 r=16)
    (f : (eleva (3^20) 5 2 238960*y)%3^20=(93494368+9*iterar 16 r)%3^20)
    (t : ℕ) : Falta r (y+3^20*t) := by
  rw [CodexBArco.correcto] at f
  apply falla l g
  have a : 2^238960 ≡ 2^238960%3^20 [MOD 3^20] := (Nat.mod_mod _ _).symm
  have b : y+3^20*t ≡ y [MOD 3^20] := Nat.add_mul_mod_self_left _ _ _
  exact (a.mul b).trans f

theorem primero (t : ℕ) : Falta 65535 (2869815595+3^20*t) :=
  comprueba (by decide) (by decide +kernel) (by decide +kernel) t

theorem ultimo (t : ℕ) : Falta 524287 (3257236084+3^20*t) :=
  comprueba (by decide) (by decide +kernel) (by decide +kernel) t

end CodexBFalla18

#print axioms CodexBFalla18.falla
#print axioms CodexBFalla18.primero
#print axioms CodexBFalla18.ultimo

