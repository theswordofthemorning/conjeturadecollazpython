/- Codificación de las ventanas anteriores a la primera visita. -/
import VisitaVecinas
namespace Franjas
open Salidas Reinicios AlturaVecinas
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

abbrev Clave := Nat × Nat × Nat
def clave (w : Casilla) : Clave := (w.z,w.c,w.t)
def datos (s : Clave) := codigos s.1 s.2.1 s.2.2
def baseFila (s : Clave) := (datos s).2.1
def cuenta (s : Clave) (k : Nat) := (datos s).2.2[k]?.getD 0

def hija (s : Clave) (a : Nat) : Clave :=
  (indice s.1 s.2.1 a, distancia s.1 s.2.1 a, resto s.2.2 a)

def prohibida (s : Clave) (a : Nat) :=
  let t := hija s a
  tapa t.1 t.2.1 (mover t.1 a (datos s).1)

def opciones (s : Clave) (a k : Nat) :=
  if prohibida s a then 0 else cuenta (hija s a) k

def sumaFila (w : Casilla) : Bool :=
  let s := clave w
  (datos s).1 == w.r && cuenta s 0 == 1 && baseFila s + cuenta s 18 ≤ 77317 &&
    (List.range 18).all fun k => cuenta s (k+1) == opciones s 0 k + opciones s 1 k

def apartadas (w v : Casilla) : Bool :=
  let a := clave w
  let b := clave v
  a == b || baseFila a + cuenta a 18 ≤ baseFila b || baseFila b + cuenta b 18 ≤ baseFila a

set_option maxHeartbeats 20000000 in
theorem sumas : casillas.all sumaFila = true := by decide +kernel

set_option maxHeartbeats 20000000 in
theorem separadas : (casillas.all fun w => casillas.all (apartadas w)) = true :=
  by decide +kernel

def Existe (s : Clave) := ∃ w ∈ casillas, clave w = s

theorem cuentaFila {s : Clave} (e : Existe s) :
    cuenta s 0=1 ∧ baseFila s + cuenta s 18 ≤ 77317 ∧
    ∀ k<18, cuenta s (k+1) = opciones s 0 k + opciones s 1 k := by
  obtain ⟨w,hw,rfl⟩ := e
  have h := List.all_eq_true.mp sumas w hw
  simp only [sumaFila,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,List.mem_range] at h
  exact ⟨h.1.1.2,h.1.2,h.2⟩

def Admite : Nat → Clave → Nat → Prop
  | 0,s,_ => Existe s
  | k+1,s,x => Existe s ∧ prohibida s (x%2) = false ∧ Admite k (hija s (x%2)) (T x)

def numero : Nat → Clave → Nat → Nat
  | 0,_,_ => 0
  | k+1,s,x =>
    numero k (hija s (x%2)) (T x) + (if x%2=0 then 0 else opciones s 0 k)

theorem acotado {k s x} (hk : k≤18) (p : Admite k s x) : numero k s x < cuenta s k := by
  induction k generalizing s x with
  | zero => rw [numero,(cuentaFila p).1]; decide
  | succ k ih =>
    obtain ⟨e,h,b⟩ := p
    have c := ih (by omega) b
    rw [numero,(cuentaFila e).2.2 k (by omega)]
    have d : numero k (hija s (x%2)) (T x) < opciones s (x%2) k := by
      simp only [opciones,h,Bool.false_eq_true,↓reduceIte]
      exact c
    rcases Nat.mod_two_eq_zero_or_one x with a|a <;> rw [a] at d ⊢ <;> simp <;> omega

theorem decodificar {k s x y} (hk : k≤18) (p : Admite k s x) (q : Admite k s y)
    (h : numero k s x=numero k s y) : Coincide k x y := by
  induction k generalizing s x y with
  | zero => trivial
  | succ k ih =>
    obtain ⟨_,a,b⟩ := p
    obtain ⟨_,c,d⟩ := q
    have v := acotado (by omega) b
    have w := acotado (by omega) d
    have ex : opciones s (x%2) k = cuenta (hija s (x%2)) k := by simp [opciones,a]
    have ey : opciones s (y%2) k = cuenta (hija s (y%2)) k := by simp [opciones,c]
    rw [← ex] at v
    rw [← ey] at w
    rw [numero,numero] at h
    have g : x%2=y%2 := by
      rcases Nat.mod_two_eq_zero_or_one x with j|j <;>
        rcases Nat.mod_two_eq_zero_or_one y with l|l <;>
        simp only [j,l,↓reduceIte,Nat.one_ne_zero] at v w h ⊢ <;> omega
    rw [g] at h b
    exact ⟨g,ih (by omega) b d (Nat.add_right_cancel h)⟩

theorem mismosBits {x y : Nat} (c : Coincide 18 x y) : x%262144=y%262144 := by
  have a := identidad c
  have b : Nat.Coprime 262144 (3^peso 18 y) :=
    Nat.Coprime.pow_right _ (by decide +kernel)
  have d : 262144 ∣ 3^peso 18 y*(x-y) := by rw [Nat.mul_sub]; omega
  have e : 262144 ∣ 3^peso 18 y*(y-x) := by rw [Nat.mul_sub]; omega
  have := b.dvd_of_dvd_mul_left d
  have := b.dvd_of_dvd_mul_left e
  omega

def codigo (s : Clave) (x : Nat) :=
  77317*(x/7077888) + (baseFila s + numero 18 s x)

theorem rango {s x} (p : Admite 18 s x) : baseFila s + numero 18 s x < 77317 := by
  have a := acotado (by decide) p
  have b := (cuentaFila (s:=s) p.1).2.1
  omega

theorem lectura {s t x y} (p : Admite 18 s x) (q : Admite 18 t y)
    (a : x%27=s.2.2) (b : y%27=t.2.2) (h : codigo s x = codigo t y) :
    s=t ∧ x=y := by
  have f := rango p
  have g := rango q
  unfold codigo at h
  have e : s=t := by
    have i := acotado (by decide) p
    have j := acotado (by decide) q
    obtain ⟨u,hu,eu⟩ := (show Existe s from p.1)
    obtain ⟨v,hv,ev⟩ := (show Existe t from q.1)
    have d := List.all_eq_true.mp (List.all_eq_true.mp separadas u hu) v hv
    simp only [apartadas,eu,ev,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at d
    rcases d with (d|d)|d
    · exact d
    · omega
    · omega
  subst t
  have c := mismosBits (decodificar (by decide) p q (by omega))
  exact ⟨rfl,by omega⟩

theorem palomar {m n : Nat} (f : Nat → Nat) (c : ∀ i<m, f i<n)
    (iny : ∀ i j, i<j → j<m → f i≠f j) : m≤n := by
  induction m generalizing n f with
  | zero => omega
  | succ m ih =>
    have b := c m (by omega)
    let g := fun i => if f i < f m then f i else f i - 1
    suffices m≤n-1 by omega
    apply ih g
    · intro i hi
      have := c i (by omega)
      have := iny i m hi (by omega)
      unfold g
      split <;> omega
    · intro i j hij hj
      have := iny i j hij (by omega)
      have := iny i m (by omega) (by omega)
      have := iny j m hj (by omega)
      unfold g
      split <;> split <;> omega

#print axioms sumas
#print axioms separadas
#print axioms lectura
end Franjas
