import CodexBBiyectaCita

/- Codex B · A partir de un umbral explícito, al trasladar la carta
   se conserva todo el orden de los visitantes. Incluso comparando
   visitantes que vieron al centro en fechas diferentes. -/
namespace CodexBOrdenDelMapa
open Salidas (iterar)
open Reinicios (peso)
open CodexBTrasladaCita (factor mueve calcula)
open CodexBTrazo (cota)
attribute [local irreducible] Salidas.T iterar peso
variable {D x y z i j k l p q : ℕ}

def limite (D : ℕ) := 6^D*(3^D+2^D)
def paso (D x i j y : ℕ) := factor D i j (peso i x) (peso j y)

theorem base (g : iterar j y = iterar i x) :
    2^i*3^peso j y*y < 2^j*3^peso i x*(x+2^(i-peso i x)) := by
  calc
    _ = 2^i*(3^peso j y*y) := mul_assoc _ _ _
    _ ≤ 2^i*(2^j*iterar j y) := Nat.mul_le_mul_left _ (BasesPadres.cota _ _)
    _ = 2^j*(2^i*iterar i x) := by rw [g,mul_left_comm]
    _ < 2^j*(2^i*(iterar i x+1)) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)) (by positivity)
    _ ≤ 2^j*(3^peso i x*(x+2^(i-peso i x))) := Nat.mul_le_mul_left _ (RelojPar.altos _ _)
    _ = _ := (mul_assoc _ _ _).symm

theorem acota (h : i≤D) (u : j≤D) (t : p ≤ i) :
    factor D i j p q*2^(i-p)≤6^D*3^D := by
  have a : 2^j≤2^D := Nat.pow_le_pow_right (by decide) u
  have b : 3^(D-q)≤3^D := Nat.pow_le_pow_right (by decide) (by omega)
  have g : 2^(D-i+(i-p))≤3^(D-i+(i-p)) := Nat.pow_le_pow_left (by decide) _
  have v := Nat.mul_le_mul_left (3^p) g
  rw [←pow_add,show p+(D-i+(i-p))=D by omega] at v
  calc
    _ = 2^j*3^(D-q)*(3^p*2^(D-i+(i-p))) := by rw [factor,pow_add,pow_add];ring
    _ ≤ 2^D*3^D*3^D := Nat.mul_le_mul (Nat.mul_le_mul a b) v
    _ = _ := by rw [←mul_pow];rfl

theorem cotas (h : i≤D) (u : j≤D) (e : iterar j y = iterar i x) :
    6^D*y < paso D x i j y*x + 6^D*3^D ∧
    paso D x i j y*x < 6^D*y + 6^D*2^D := by
  let b := 2^(D-i)*3^(D-peso j y)
  have g : 0<b := by unfold b;positivity
  obtain ⟨f,v⟩ := calcula (d:=j) (w:=peso i x) h ((cota j y).trans u)
  have a := Nat.mul_lt_mul_of_pos_right (base e) g
  have c := Nat.mul_lt_mul_of_pos_right (base e.symm) g
  unfold paso
  unfold b at a c
  rw [mul_right_comm _ y,mul_right_comm _ (x+_),←v,←f,mul_add] at a
  rw [mul_right_comm _ x,mul_right_comm _ (y+_),←v,←f,mul_add] at c
  exact ⟨a.trans_le (Nat.add_le_add_left (acota h u (cota i x)) _),
    c.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0<2) (show j-peso j y≤D by omega))) _)⟩

theorem separados (g : limite D≤x)
    (h : i≤D) (u : j≤D) (e : iterar j y = iterar i x)
    (v : k≤D) (t : l≤D) (a : iterar l z = iterar k x)
    (b : paso D x i j y < paso D x k l z) : y<z := by
  have A := (cotas h u e).1
  have B := (cotas v t a).2
  have C := Nat.mul_le_mul_right x b
  rw [Nat.succ_mul] at C
  rw [limite,mul_add] at g
  exact Nat.lt_of_mul_lt_mul_left (by omega : 6^D*y<6^D*z)

theorem orden (g : limite D≤x)
    (h : i≤D) (u : j≤D) (e : iterar j y = iterar i x)
    (v : k≤D) (t : l≤D) (a : iterar l z = iterar k x) (n : ℕ) :
    mueve x i D j y n ≤ mueve x k D l z n ↔ y≤z := by
  change y+paso D x i j y*n ≤ z+paso D x k l z*n ↔ _
  rcases lt_trichotomy (paso D x i j y) (paso D x k l z) with w|w|w
  · have := separados g h u e v t a w
    have := Nat.mul_le_mul_right n w.le
    omega
  · rw [w,add_le_add_iff_right]
  have := separados g v t a h u e w
  have := Nat.mul_le_mul_right n w.le
  omega

end CodexBOrdenDelMapa
#print axioms CodexBOrdenDelMapa.acota
#print axioms CodexBOrdenDelMapa.cotas
#print axioms CodexBOrdenDelMapa.separados
#print axioms CodexBOrdenDelMapa.orden
