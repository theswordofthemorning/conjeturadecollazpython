import CodexBPorEncimaDeLaCima

/- Codex B · Una ventana por encima de cada cima está vacía de
   compañeros menores de peso acotado. El presupuesto cuenta impares,
   sin limitar por separado la fecha de llegada del compañero. -/
namespace CodexBIntervaloProhibido
open Salidas (T iterar)
open Reinicios (peso)
open CodexBCuatroViajeros (origen)
open CodexBPorEncimaDeLaCima (retira residuo crece corto separa)
attribute [local irreducible] T iterar peso
variable {i j d p z y n k m a b v c e r w g : ℕ}
set_option maxHeartbeats 3000000

theorem limite (l : z≤16) (d : ℕ) : iterar d z≤80 := by
  rcases lt_or_eq_of_le l with h|rfl
  · exact (CodexBQuinceOrigenes.casos (by omega : z≤15) d).1
  cases d with
  | zero => rw [iterar];omega
  | succ d =>
    rw [iterar,show T 16=8 by decide +kernel]
    exact (CodexBQuinceOrigenes.casos (by decide : 8≤15) d).1

theorem pequeno (f : iterar d y=z+16*g) (l : z≤g)
    (a : 3^peso d y*c=16*g*(3^b*v))
    (h : y+2^d*c<origen b v) : y≤16 := by
  by_contra! t
  unfold origen at h
  have c₁ : 2^d*c<16*(3^b*v) := by omega
  have c₂ : 2^d*g<3^peso d y := by
    apply Nat.lt_of_mul_lt_mul_right (a:=16*(3^b*v))
    calc
      _ = 2^d*(16*g*(3^b*v)) := by ring
      _ = 3^peso d y*(2^d*c) := by rw [←a];ring
      _ < _ := Nat.mul_lt_mul_of_pos_left c₁ (by positivity)
  have b₁ := BasesPadres.cota d y
  rw [f] at b₁
  exact (show 3^peso d y*y<3^peso d y*y from calc
    _ ≤ 2^d*(z+16*g) := b₁
    _ ≤ 2^d*(g*17) := Nat.mul_le_mul_left _ (by omega)
    _ = 2^d*g*17 := (mul_assoc _ _ _).symm
    _ < 3^peso d y*17 := Nat.mul_lt_mul_of_pos_right c₂ (by decide)
    _ ≤ _ := Nat.mul_le_mul_left _ t).false

theorem imposible (h : y<origen b v) (g₁ : 5<g) (l : z≤g) (q : peso d y≤b)
    (f : iterar d y=z+16*g+16*g*(3^b*v)) : False := by
  let C := 16*g*(3^(b-peso d y)*v)
  have a : 3^peso d y*C=16*g*(3^b*v) := by
    unfold C
    rw [mul_left_comm,←mul_assoc (3^peso d y),←pow_add,Nat.add_sub_of_le q]
  rw [←a] at f
  obtain ⟨r,E,F,H⟩ := retira f
  rw [F] at a
  rw [E] at h
  have := limite (pequeno H l a h) d
  omega

theorem vacio (t : 7≤m) (e : origen b v+1=2^m*c) (q : y<origen b v)
    (l : peso n y≤p+b) (f : iterar n y=a+3^p*c) (u : 0<a) (h : 3^(m-1)*a≤3^p) :
    False := by
  rcases le_or_gt (peso n y) p with L|L
  · exact corto t (by omega : y<2^m*c) L f u h
  obtain ⟨d,k,H,J,G⟩ := separa L.le
  rw [←H,Salidas.sumar,←J] at f
  obtain ⟨z,B,R,A⟩ := residuo f u
  rw [J] at A
  obtain ⟨K,V,U⟩ := crece t R A h
  have E : 2^k*c=16*2^(k-m)+16*2^(k-m)*(3^b*v) := by
    rw [show (2:ℕ)^k=2^(k-m)*2^m by rw [←pow_add,Nat.sub_add_cancel K],mul_assoc,←e,origen]
    ring
  rw [E,←add_assoc] at B
  exact imposible q V U (by omega : peso d y≤b) B

end CodexBIntervaloProhibido
#print axioms CodexBIntervaloProhibido.limite
#print axioms CodexBIntervaloProhibido.pequeno
#print axioms CodexBIntervaloProhibido.vacio
