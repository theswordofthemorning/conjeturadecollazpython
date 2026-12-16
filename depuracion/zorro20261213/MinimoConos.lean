/- Comparación racional con (n/a)^(p/q), por inducción sobre la
   cardinalidad del cono de visitantes, a corte n fijo. -/
import EntradasConos
namespace IndiceOnce.Conos
set_option maxHeartbeats 1600000

def Factor (B C a : Nat) : Nat := if a%9=2 then B else if a%9=8 then C else 0

structure Pesos (p q D A B C : Nat) : Prop where
  rango : p≤q
  grado : 0<q
  den : 0<D
  primera : A^q * 4^p ≤ D^q
  segunda : B^q * 4^p ≤ D^q * 3^p
  tercera : C^q * 2^p ≤ D^q * 3^p

structure Tabla (D A B C K : Nat) (c : Nat → Nat) : Prop where
  rango : ∀ a, a%3=2 → 0<c a ∧ c a≤K
  filas : ∀ a, a%3=2 →
    D*c a ≤ A*c (4*a) + Activa a * (Factor B C a * c (Hija a))

def Prueba (p q a n M L : Nat) : Prop := M^q * a^p ≤ L^q * n^p

variable {p q D A B C K a n M L : Nat} {c : Nat → Nat}

theorem ajusta {b r t : Nat} (h : Prueba p q a n M L)
    (paso : 3*b≤r*a) (peso : t^q * r^p ≤ D^q * 3^p) :
    Prueba p q b n (M*t) (L*D) := by
  have v : t^q*(3*b)^p ≤ D^q*3^p*a^p := by
    apply Nat.le_trans (Nat.mul_le_mul_left (t^q) (Nat.pow_le_pow_left paso p))
    rw [Nat.mul_pow,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ peso
  unfold Prueba at *
  rw [Nat.mul_pow] at v
  apply Nat.le_of_mul_le_mul_left (c:=3^p) _ (Nat.pow_pos (by decide))
  rw [Nat.mul_pow,Nat.mul_pow]
  calc
    _ = M^q * (t^q*(3^p*b^p)) := by ac_rfl
    _ ≤ M^q * (D^q*3^p*a^p) := Nat.mul_le_mul_left _ v
    _ = D^q*3^p*(M^q*a^p) := by ac_rfl
    _ ≤ D^q*3^p*(L^q*n^p) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

theorem aplicaPesos (w : Pesos p q D A B C) (h : Prueba p q a n M L) :
    Prueba p q (4*a) n (M*A) (L*D) ∧
    Prueba p q (Hija a) n (M*Factor B C a) (L*D) := by
  constructor
  · apply ajusta (r:=3*4) h (by omega)
    rw [Nat.mul_pow, Nat.mul_comm (3^p), ←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ w.primera
  unfold Hija Factor
  split
  · exact ajusta h (by omega) w.segunda
  split
  · exact ajusta h (by omega) w.tercera
  simp [Prueba,Nat.zero_pow w.grado]

theorem borde (w : Pesos p q D A B C) (h : Prueba p q a n M L)
    (o : 0<a) (s : n<4*a) : M≤4*L := by
  have t : M^q*a^p≤(4*L)^q*a^p := by
    calc
      _ ≤ L^q*n^p := h
      _ ≤ L^q*(4*a)^p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt s) _)
      _ = 4^p*(L^q*a^p) := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ 4^q*(L^q*a^p) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) w.rango)
      _ = _ := by rw [Nat.mul_pow]; ac_rfl
  have r := Nat.le_of_mul_le_mul_right t (Nat.pow_pos o)
  exact Nat.le_of_not_lt (fun z => (Nat.not_lt.mpr r) (Nat.pow_lt_pow_left z (Nat.ne_of_gt w.grado)))

theorem induccion (w : Pesos p q D A B C) (v : Tabla D A B C K c)
    (h : Raiz a) (s : a≤n) (r : Prueba p q a n M L) (l : 0<L) :
    M*c a < L*(5*K)*Cuenta a n := by
  suffices g : ∀ t a M L, Cuenta a n=t → Raiz a → a≤n → Prueba p q a n M L → 0<L →
      M*c a < L*(5*K)*Cuenta a n from g _ _ _ _ rfl h s r l
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro a M L et ha an test pos
    obtain ⟨cp,ck⟩ := v.rango a ha.2.1
    have kp : 0<K := by omega
    have f := baja ha an
    by_cases u : 4*a≤n
    · obtain ⟨h1,h2,lt⟩ := hijas ha
      obtain ⟨s1,s2⟩ := menor ha an
      obtain ⟨r1,r2⟩ := aplicaPesos w test
      have pl := Nat.mul_pos pos w.den
      have i := ih _ (show Cuenta (4*a) n<t by omega) _ _ _ rfl h1 u r1 pl
      have j := ih _ (show Cuenta (Hija a) n<t by omega) _ _ _ rfl h2 (Nat.le_trans lt u) r2 pl
      apply Nat.lt_of_mul_lt_mul_left (a:=D)
      calc
        _ = M*(D*c a) := by ac_rfl
        _ ≤ M*(A*c (4*a) + Activa a*(Factor B C a*c (Hija a))) :=
            Nat.mul_le_mul_left _ (v.filas a ha.2.1)
        _ = M*A*c (4*a) + Activa a*(M*Factor B C a*c (Hija a)) := by rw [Nat.mul_add]; ac_rfl
        _ < L*D*(5*K)*Cuenta (4*a) n + Activa a*(L*D*(5*K)*Cuenta (Hija a) n) :=
            Nat.add_lt_add_of_lt_of_le i (Nat.mul_le_mul_left _ (Nat.le_of_lt j))
        _ = L*D*(5*K)*(Cuenta (4*a) n+Activa a*Cuenta (Hija a) n) := by rw [Nat.mul_add]; ac_rfl
        _ ≤ L*D*(5*K)*Cuenta a n := Nat.mul_le_mul_left _ (Nat.le_of_lt f)
        _ = _ := by ac_rfl
    have z := borde w test ha.1 (Nat.lt_of_not_ge u)
    have k : 0<Cuenta a n := by omega
    calc
      _ ≤ 4*L*K := Nat.mul_le_mul z ck
      _ = 4*(L*K) := by ac_rfl
      _ < 5*(L*K) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos pos kp)
      _ = L*(5*K) := by ac_rfl
      _ ≤ _ := Nat.le_mul_of_pos_right _ k

theorem potencia (w : Pesos p q D A B C) (v : Tabla D A B C K c)
    (h : Raiz a) (s : a≤n) :
    (c a)^q*n^p < (5*K*Cuenta a n)^q*a^p := by
  apply Nat.lt_of_not_ge
  intro r
  have z := induccion w v h s (M:=5*K*Cuenta a n) (L:=c a) r (v.rango a h.2.1).1
  exact Nat.ne_of_lt z (by ac_rfl)

#print axioms ajusta
#print axioms aplicaPesos
#print axioms borde
#print axioms induccion
#print axioms potencia
end IndiceOnce.Conos
