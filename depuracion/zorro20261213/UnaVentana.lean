/- Código de las ventanas de 16 cifras en la tabla módulo 81.
   Se usa la partición por rangos de VentanasVisita, con módulo 81·2¹⁶. -/
import UnaMarca
namespace Franjas.Una
open Salidas Reinicios AlturaVecinas
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def datos81 (s : Clave) := tabla s.1 s.2.1 s.2.2
def baseFila81 (s : Clave) := (datos81 s).2.1
def cuenta81 (s : Clave) (k : Nat) := (datos81 s).2.2[k]?.getD 0

def hija81 (s : Clave) (a : Nat) : Clave :=
  (indice s.1 s.2.1 a, distancia s.1 s.2.1 a, resto81 s.2.2 a)

def prohibida81 (s : Clave) (a : Nat) :=
  let t := hija81 s a
  fuera s.1 s.2.1 a || tapa t.1 t.2.1 (mover t.1 a (datos81 s).1)

def opciones81 (s : Clave) (a k : Nat) :=
  if prohibida81 s a then 0 else cuenta81 (hija81 s a) k

def sumaFila81 (w : Casilla) : Bool :=
  let s := clave w
  (datos81 s).1 == w.r && cuenta81 s 0 == 1 && baseFila81 s + cuenta81 s 16 ≤ 342929 &&
    (List.range 16).all fun k => cuenta81 s (k+1) == opciones81 s 0 k + opciones81 s 1 k

def apartadas81 (w v : Casilla) : Bool :=
  let a := clave w
  let b := clave v
  a == b || baseFila81 a + cuenta81 a 16 ≤ baseFila81 b || baseFila81 b + cuenta81 b 16 ≤ baseFila81 a

set_option maxHeartbeats 150000000 in
theorem sumas81 : filas.all sumaFila81 = true := by decide +kernel

set_option maxHeartbeats 150000000 in
theorem separadas81 : (filas.all fun w => filas.all (apartadas81 w)) = true :=
  by decide +kernel

def Existe81 (s : Clave) := ∃ w ∈ filas, clave w = s

theorem cuentaFila81 {s : Clave} (e : Existe81 s) :
    cuenta81 s 0=1 ∧ baseFila81 s + cuenta81 s 16 ≤ 342929 ∧
    ∀ k<16, cuenta81 s (k+1) = opciones81 s 0 k + opciones81 s 1 k := by
  obtain ⟨w,hw,rfl⟩ := e
  have h := List.all_eq_true.mp sumas81 w hw
  simp only [sumaFila81,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,List.mem_range] at h
  exact ⟨h.1.1.2,h.1.2,h.2⟩

def Admite81 : Nat → Clave → Nat → Prop
  | 0,s,_ => Existe81 s
  | k+1,s,x => Existe81 s ∧ prohibida81 s (x%2) = false ∧ Admite81 k (hija81 s (x%2)) (T x)

def numero81 : Nat → Clave → Nat → Nat
  | 0,_,_ => 0
  | k+1,s,x =>
    numero81 k (hija81 s (x%2)) (T x) + (if x%2=0 then 0 else opciones81 s 0 k)

theorem acotado81 {k s x} (hk : k≤16) (p : Admite81 k s x) : numero81 k s x < cuenta81 s k := by
  induction k generalizing s x with
  | zero => rw [numero81,(cuentaFila81 p).1]; decide
  | succ k ih =>
    obtain ⟨e,h,b⟩ := p
    have c := ih (by omega) b
    rw [numero81,(cuentaFila81 e).2.2 k (by omega)]
    have d : numero81 k (hija81 s (x%2)) (T x) < opciones81 s (x%2) k := by
      simp only [opciones81,h,Bool.false_eq_true,↓reduceIte]
      exact c
    rcases Nat.mod_two_eq_zero_or_one x with a|a <;> rw [a] at d ⊢ <;> simp <;> omega

theorem decodificar81 {k s x y} (hk : k≤16) (p : Admite81 k s x) (q : Admite81 k s y)
    (h : numero81 k s x=numero81 k s y) : Coincide k x y := by
  induction k generalizing s x y with
  | zero => trivial
  | succ k ih =>
    obtain ⟨_,a,b⟩ := p
    obtain ⟨_,c,d⟩ := q
    have v := acotado81 (by omega) b
    have w := acotado81 (by omega) d
    have ex : opciones81 s (x%2) k = cuenta81 (hija81 s (x%2)) k := by simp [opciones81,a]
    have ey : opciones81 s (y%2) k = cuenta81 (hija81 s (y%2)) k := by simp [opciones81,c]
    rw [← ex] at v
    rw [← ey] at w
    rw [numero81,numero81] at h
    have g : x%2=y%2 := by
      rcases Nat.mod_two_eq_zero_or_one x with j|j <;>
        rcases Nat.mod_two_eq_zero_or_one y with l|l <;>
        simp only [j,l,↓reduceIte,Nat.one_ne_zero] at v w h ⊢ <;> omega
    rw [g] at h b
    exact ⟨g,ih (by omega) b d (Nat.add_right_cancel h)⟩

theorem mismosBits81 {x y : Nat} (c : Coincide 16 x y) : x%65536=y%65536 := by
  have a := identidad c
  have b : Nat.Coprime 65536 (3^peso 16 y) :=
    Nat.Coprime.pow_right _ (by decide +kernel)
  have d : 65536 ∣ 3^peso 16 y*(x-y) := by rw [Nat.mul_sub]; omega
  have e : 65536 ∣ 3^peso 16 y*(y-x) := by rw [Nat.mul_sub]; omega
  have := b.dvd_of_dvd_mul_left d
  have := b.dvd_of_dvd_mul_left e
  omega

def codigo81 (s : Clave) (x : Nat) :=
  342929*(x/5308416) + (baseFila81 s + numero81 16 s x)

theorem rango81 {s x} (p : Admite81 16 s x) : baseFila81 s + numero81 16 s x < 342929 := by
  have a := acotado81 (by decide) p
  have b := (cuentaFila81 (s:=s) p.1).2.1
  omega

theorem lectura81 {s t x y} (p : Admite81 16 s x) (q : Admite81 16 t y)
    (a : x%81=s.2.2) (b : y%81=t.2.2) (h : codigo81 s x = codigo81 t y) :
    s=t ∧ x=y := by
  have f := rango81 p
  have g := rango81 q
  unfold codigo81 at h
  have e : s=t := by
    have i := acotado81 (by decide) p
    have j := acotado81 (by decide) q
    obtain ⟨u,hu,eu⟩ := (show Existe81 s from p.1)
    obtain ⟨v,hv,ev⟩ := (show Existe81 t from q.1)
    have d := List.all_eq_true.mp (List.all_eq_true.mp separadas81 u hu) v hv
    simp only [apartadas81,eu,ev,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at d
    rcases d with (d|d)|d
    · exact d
    · omega
    · omega
  subst t
  have c := mismosBits81 (decodificar81 (by decide) p q (by omega))
  exact ⟨rfl,by omega⟩

#print axioms lectura81
end Franjas.Una
