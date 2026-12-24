import CodexBAvocetasRelojesCompletos

/- Codex B · R711 · Avocetas. Dos umbrales enteros permiten exigir huecos de longitud exponencial aun con ambos relojes completos y todos los prefijos escalados. -/
namespace CodexBAvocetasDesdeSetecientosCuatro
open CodexBAvocetasRelojesCompletos (aciertos cota_final)

def cota (m n : ℕ) := 2048*(m*n+m+8)
def Margen (m n : ℕ) := 2^n*cota m n*31^(m*n)<32^(m*n)

variable {m n b d : ℕ}

theorem paso (v : 8*31^m≤3*32^m) (u : 2≤n) :
    2*cota m (n+1)*31^m ≤ cota m n*32^m := by
  have h : 3*cota m (n+1)≤4*cota m n := by
    unfold cota
    rw [Nat.mul_succ m n]
    have f := Nat.mul_le_mul_left m u
    omega
  apply Nat.le_of_mul_le_mul_left (c:=3) _ (by decide)
  calc
    _ = (3*cota m (n+1))*(2*31^m) := by ring
    _ ≤ 4*cota m n*(2*31^m) := Nat.mul_le_mul_right _ h
    _ = cota m n*(8*31^m) := by ring
    _ ≤ cota m n*(3*32^m) := Nat.mul_le_mul_left _ v
    _ = _ := by ring

theorem persiste (v : 8*31^m≤3*32^m) (u : 2≤b) (f : Margen m b) (l : b≤n) :
    Margen m n := by
  induction n, l using Nat.le_induction with
  | base => exact f
  | succ n a ih =>
    unfold Margen at *
    rw [Nat.mul_succ,pow_add _ (m*n),pow_add _ (m*n),pow_succ 2 n]
    calc
      _ = 2^n*31^(m*n)*(2*cota m (n+1)*31^m) := by ring
      _ ≤ 2^n*31^(m*n)*(cota m n*32^m) := Nat.mul_le_mul_left _ (paso v (u.trans a))
      _ = 2^n*cota m n*31^(m*n)*32^m := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by positivity)

theorem interpola (p : 0<m) (f : Margen m (d/m)) :
    2^(d/m)*(2048*(d+9))*31^d<32^d := by
  have g := Nat.mod_add_div d m
  have a := Nat.mod_lt d p
  have b : 2048*(d+9)≤cota m (d/m) := by unfold cota;omega
  calc
    _ ≤ 2^(d/m)*cota m (d/m)*31^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b)
    _ = 2^(d/m)*cota m (d/m)*31^(m*(d/m))*31^(d%m) := by
      rw [mul_assoc _ (31^(m*(d/m))),←pow_add,add_comm (m*(d/m)),g]
    _ < 32^(m*(d/m))*32^(d%m) := lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right f (by positivity)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by rw [←pow_add,add_comm,g]

theorem pocas (p : 0<m) (f : Margen m (d/m)) :
    (aciertos d).card+1<2^(d-d/m) := by
  have h : 16^d*((aciertos d).card+1) ≤ 2048*(d+9)*31^d := by
    have a := cota_final d
    have b := Nat.pow_le_pow_left (show 16≤(31:ℕ) by decide) d
    rw [mul_add,mul_one]
    rw [show 2048*(d+9)=2048*(d+8)+2048 by omega,add_mul]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(d/m)*16^d)
  calc
    _ = 2^(d/m)*(16^d*((aciertos d).card+1)) := by ring
    _ ≤ 2^(d/m)*(2048*(d+9)*31^d) := Nat.mul_le_mul_left _ h
    _ < 32^d := by rw [←mul_assoc];exact interpola p f
    _ = _ := by rw [mul_right_comm,←pow_add,Nat.add_sub_of_le (Nat.div_le_self ..),←mul_pow];rfl

theorem sesenta_y_cuatro (u : 704≤d) : (aciertos d).card+1<2^(d-d/64) :=
  pocas (by decide) (persiste (b:=11) (by decide +kernel) (by decide)
    (by unfold Margen cota;decide +kernel) (by omega))

theorem treinta_y_dos (u : 1504≤d) : (aciertos d).card+1<2^(d-d/32) :=
  pocas (by decide) (persiste (b:=47) (by decide +kernel) (by decide)
    (by unfold Margen cota;decide +kernel) (by omega))

end CodexBAvocetasDesdeSetecientosCuatro
#print axioms CodexBAvocetasDesdeSetecientosCuatro.paso
#print axioms CodexBAvocetasDesdeSetecientosCuatro.persiste
#print axioms CodexBAvocetasDesdeSetecientosCuatro.interpola
#print axioms CodexBAvocetasDesdeSetecientosCuatro.pocas
#print axioms CodexBAvocetasDesdeSetecientosCuatro.sesenta_y_cuatro
#print axioms CodexBAvocetasDesdeSetecientosCuatro.treinta_y_dos
