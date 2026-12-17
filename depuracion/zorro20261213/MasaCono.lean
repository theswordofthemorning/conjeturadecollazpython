/- Adaptación de MinimoConos. La cuenta libre sólo ordena la inducción.
   La cota inferior se impone a los lados de una única componente. -/
import FranjaCono
namespace FranjaCono
open IndiceOnce.Conos TrasladoCono
set_option maxHeartbeats 2000000

variable {p q D A B C K a n M R L H y : Nat} {c : Nat → Nat}


noncomputable def visitas (L : Nat) (f : Nat → Prop) (a : Nat) :=
  contar (fun i => f i ∧ Visita (9*i+2) a) L

def Cubre (L H y n : Nat) (f : Nat → Prop) :=
  ∀ b, Raiz b → b≤n → n<4*b → Enlace L H y b → 0<visitas L f b

variable {f : Nat → Prop}

theorem pesoDeVisitas (w : Pesos p q D A B C) (v : Tabla D A B C K c)
    (cubre : Cubre L H y n f)
    (h : Raiz a) (s : a≤n) (lim : 16*n<9*L+2) (e : Enlace L H y a) (r : Prueba p q a n M R) (l : 0<R) :
    M*c a < R*(5*K)*visitas L f a := by
  suffices g : ∀ t a M R, Cuenta a n=t → Raiz a → a≤n → Enlace L H y a → Prueba p q a n M R → 0<R →
      M*c a < R*(5*K)*visitas L f a from g _ _ _ _ rfl h s e r l
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro a M R et ha an enlace test pos
    obtain ⟨cp,ck⟩ := v.rango a ha.2.1
    have kp : 0<K := by omega

    by_cases u : 4*a≤n
    · obtain ⟨e1,e2⟩ := ramas enlace ha (by omega)
      have aporteHijas := separar f ha L
      obtain ⟨h1,h2,lt⟩ := hijas ha
      obtain ⟨s1,s2⟩ := menor ha an
      obtain ⟨r1,r2⟩ := aplicaPesos w test
      have pl := Nat.mul_pos pos w.den
      have i := ih _ (show Cuenta (4*a) n<t by omega) _ _ _ rfl h1 u e1 r1 pl
      have j := ih _ (show Cuenta (Hija a) n<t by omega) _ _ _ rfl h2 (Nat.le_trans lt u) e2 r2 pl
      apply Nat.lt_of_mul_lt_mul_left (a:=D)
      calc
        _ = M*(D*c a) := by ac_rfl
        _ ≤ M*(A*c (4*a) + Activa a*(Factor B C a*c (Hija a))) :=
            Nat.mul_le_mul_left _ (v.filas a ha.2.1)
        _ = M*A*c (4*a) + Activa a*(M*Factor B C a*c (Hija a)) := by rw [Nat.mul_add]; ac_rfl
        _ < R*D*(5*K)*visitas L f (4*a) + Activa a*(R*D*(5*K)*visitas L f (Hija a)) :=
            Nat.add_lt_add_of_lt_of_le i (Nat.mul_le_mul_left _ (Nat.le_of_lt j))
        _ = R*D*(5*K)*(visitas L f (4*a)+Activa a*visitas L f (Hija a)) := by rw [Nat.mul_add]; ac_rfl
        _ ≤ R*D*(5*K)*visitas L f a := Nat.mul_le_mul_left _ aporteHijas
        _ = _ := by ac_rfl
    have z := borde w test ha.1 (Nat.lt_of_not_ge u)
    have k := cubre a ha an (Nat.lt_of_not_ge u) enlace
    calc
      _ ≤ 4*R*K := Nat.mul_le_mul z ck
      _ = 4*(R*K) := by ac_rfl
      _ < 5*(R*K) := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos pos kp)
      _ = R*(5*K) := by ac_rfl
      _ ≤ _ := Nat.le_mul_of_pos_right _ k

theorem potenciaDeVisitas (w : Pesos p q D A B C) (v : Tabla D A B C K c)
    (cubre : Cubre L H y n f)
    (h : Raiz a) (s : a≤n) (lim : 16*n<9*L+2) (e : Enlace L H y a) :
    (c a)^q*n^p < (5*K*visitas L f a)^q*a^p := by
  apply Nat.lt_of_not_ge
  intro r
  have z := pesoDeVisitas w v cubre h s lim e (M:=5*K*visitas L f a) (R:=c a) r (v.rango a h.2.1).1
  exact Nat.ne_of_lt z (by ac_rfl)

theorem porRamas (w : Pesos p q D A B C) (v : Tabla D A B C K c)
    (h : Raiz a) (s : a≤n) (lim : 16*n<9*L+2) (e : Enlace L H y a) (r : Prueba p q a n M R) (l : 0<R) :
    M*c a < R*(5*K)*parte L H y n a :=
  pesoDeVisitas w v (f:=Banda L H y n) (fun _ g z b => extremo g z b lim) h s lim e r l

theorem porPotencia (w : Pesos p q D A B C) (v : Tabla D A B C K c)
    (h : Raiz a) (s : a≤n) (lim : 16*n<9*L+2) (e : Enlace L H y a) :
    (c a)^q*n^p < (5*K*parte L H y n a)^q*a^p :=
  potenciaDeVisitas w v (f:=Banda L H y n) (fun _ g z b => extremo g z b lim) h s lim e

end FranjaCono
#print axioms FranjaCono.potenciaDeVisitas
#print axioms FranjaCono.porRamas
#print axioms FranjaCono.porPotencia
