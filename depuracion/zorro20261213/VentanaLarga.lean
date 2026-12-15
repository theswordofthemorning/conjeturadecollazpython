/- Ventanas de 18+k entradas sin generar otra tabla para cada k. -/
import RestoSimultanea
namespace Franjas.VentanaLarga
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 7000000

def razon (w : Casilla) : Bool :=
  let s := clave w
  2*(opciones s 0 18+opciones s 1 18)≤3*cuenta s 18

theorem escala : casillas.all razon := by decide +kernel

def ancho (k x : Nat) := 3^k*x/2^k

theorem contenido {k a b c : Nat} (h : 2*(a+b)≤3*c) :
    ancho k a+ancho k b≤ancho (k+1) c := by
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos (k+1))).mpr
  have u := Nat.div_mul_le_self (3^k*a) (2^k)
  have v := Nat.div_mul_le_self (3^k*b) (2^k)
  have w := Nat.mul_le_mul_left (3^k) h
  rw [Nat.mul_left_comm,←Nat.mul_assoc (3^k) 3 c,Nat.mul_add (3^k)] at w
  unfold ancho
  rw [Nat.pow_succ,Nat.pow_succ,←Nat.mul_assoc,Nat.add_mul]
  omega

theorem juntar {k a b : Nat} : ancho k a+ancho k b≤ancho k (a+b) := by
  unfold ancho
  rw [Nat.mul_add]
  apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

theorem crece {k a b : Nat} (h : a≤b) : ancho k a≤ancho k b :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

def localiza : Nat → Clave → Nat → Nat
  | 0,s,x => numero 18 s x
  | k+1,s,x => localiza k (hija s (x%2)) (T x) +
    (if x%2=0 then 0 else ancho k (opciones s 0 18))

theorem sitio {k s x} (p : Admite (18+k) s x) :
    localiza k s x<ancho k (cuenta s 18) := by
  induction k generalizing s x with
  | zero => simpa only [localiza,ancho,Nat.pow_zero,Nat.one_mul,Nat.div_one] using
      acotado (Nat.le_refl 18) (show Admite 18 s x from p)
  | succ k ih =>
    obtain ⟨e,h,b⟩ := p
    have c := ih b
    have v : 2*(opciones s 0 18+opciones s 1 18)≤3*cuenta s 18 := by
      obtain ⟨w,f,rfl⟩ := e
      exact of_decide_eq_true (List.all_eq_true.mp escala w f)
    have d : localiza k (hija s (x%2)) (T x) < ancho k (opciones s (x%2) 18) := by
      simp only [opciones,h,Bool.false_eq_true,↓reduceIte]
      exact c
    rw [localiza]
    apply Nat.lt_of_lt_of_le _ (contenido v)
    rcases Nat.mod_two_eq_zero_or_one x with a|a <;> rw [a] at d ⊢ <;> simp <;> omega

theorem decodifica {k s x y} (p : Admite (18+k) s x) (q : Admite (18+k) s y)
    (h : localiza k s x=localiza k s y) : Coincide (18+k) x y := by
  induction k generalizing s x y with
  | zero => exact Franjas.decodificar (Nat.le_refl 18) p q h
  | succ k ih =>
    obtain ⟨_,a,b⟩ := p
    obtain ⟨_,c,d⟩ := q
    have v := sitio (k:=k) b
    have w := sitio (k:=k) d
    have ex : opciones s (x%2) 18 = cuenta (hija s (x%2)) 18 := by simp [opciones,a]
    have ey : opciones s (y%2) 18 = cuenta (hija s (y%2)) 18 := by simp [opciones,c]
    rw [←ex] at v
    rw [←ey] at w
    rw [localiza,localiza] at h
    have g : x%2=y%2 := by
      rcases Nat.mod_two_eq_zero_or_one x with j|j <;>
        rcases Nat.mod_two_eq_zero_or_one y with e|e <;>
        simp only [j,e,↓reduceIte,Nat.one_ne_zero] at v w h ⊢ <;> omega
    rw [g] at h b
    exact ⟨g,ih b d (Nat.add_right_cancel h)⟩

#print axioms escala

def codigo60 (s : Clave) (x : Nat) :=
  1923569466880*(x/31128880624384868352) +
    (ancho 42 (baseFila s)+localiza 42 s x)

theorem rango60 {s x} (p : Admite 60 s x) :
    ancho 42 (baseFila s)+localiza 42 s x<1923569466880 := by
  have g := Nat.add_lt_add_left (sitio (k:=42) p) (ancho 42 (baseFila s))
  exact Nat.lt_of_lt_of_le g (Nat.le_trans juntar (Nat.le_trans
    (crece (cuentaFila (s:=s) p.1).2.1) (by decide)))

theorem mismosBits60 {x y : Nat} (c : Coincide 60 x y) :
    x%1152921504606846976=y%1152921504606846976 := by
  have a := identidad c
  have b : Nat.Coprime 1152921504606846976 (3^peso 60 y) :=
    Nat.Coprime.pow_right _ (by decide +kernel)
  have d : 1152921504606846976 ∣ 3^peso 60 y*(x-y) := by rw [Nat.mul_sub]; omega
  have e : 1152921504606846976 ∣ 3^peso 60 y*(y-x) := by rw [Nat.mul_sub]; omega
  have := b.dvd_of_dvd_mul_left d
  have := b.dvd_of_dvd_mul_left e
  omega

theorem separar {A B u v : Nat} (hu : u<1923569466880) (hv : v<1923569466880)
    (e : 1923569466880*A+u=1923569466880*B+v) : A=B ∧ u=v := by omega

theorem mismos {x y : Nat} (a : x%27=y%27) (b : x%1152921504606846976=y%1152921504606846976)
    (c : x/31128880624384868352=y/31128880624384868352) : x=y := by
  have d : Nat.Coprime 27 1152921504606846976 := by decide
  have dif (u v : Nat) (p : u%27=v%27)
      (q : u%1152921504606846976=v%1152921504606846976)
      (e : u/31128880624384868352=v/31128880624384868352) : u≤v := by
    have f : 31128880624384868352 ∣ u-v :=
      d.mul_dvd_of_dvd_of_dvd (by clear q e; omega) (by clear p e; omega)
    clear p q
    by_cases z : u≤v
    · exact z
    have := Nat.le_of_dvd (by omega : 0<u-v) f
    omega
  exact Nat.le_antisymm (dif x y a b c) (dif y x a.symm b.symm c.symm)

theorem lectura60 {s t x y} (p : Admite 60 s x) (q : Admite 60 t y)
    (a : x%27=s.2.2) (b : y%27=t.2.2) (h : codigo60 s x=codigo60 t y) :
    s=t ∧ x=y := by
  have f := rango60 p
  have g := rango60 q
  obtain ⟨m,eq⟩ := separar f g h
  clear h f g
  have e : s=t := by
    have i := sitio (k:=42) p
    have j := sitio (k:=42) q
    obtain ⟨u,hu,eu⟩ := (show Existe s from p.1)
    obtain ⟨v,hv,ev⟩ := (show Existe t from q.1)
    have d := List.all_eq_true.mp (List.all_eq_true.mp separadas u hu) v hv
    simp only [apartadas,eu,ev,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at d
    rcases d with (d|d)|d
    · exact d
    · have := Nat.le_trans juntar (crece (k:=42) d); omega
    · have := Nat.le_trans juntar (crece (k:=42) d); omega
  subst t
  have c := mismosBits60 (decodifica (k:=42) p q (Nat.add_left_cancel eq))
  exact ⟨rfl,mismos (a.trans b.symm) c m⟩

#print axioms lectura60
end Franjas.VentanaLarga
