import LeyAfin

/- La cota de producto se usa como hipótesis de procedencia externa.
   El resto de las comparaciones son desigualdades de naturales. -/
namespace BandasPrecio
open Salidas Reinicios Cota CitasProporcionales PrimeraAfin PanelAfin
variable {x y d m H J B h L r a : ℕ}

def Control (d x : ℕ) : Prop :=
  10000*2^d*iterar d x ≤ 10241*3^peso d x*x

def Altos : Prop :=
  ∀ x d, Inicial d x → (∀ i<d, 2^71 ≤ iterar i x) → Control d x

def Fase (B : ℕ) : Prop := ∃ a : ℕ,
  10241*2^a < 10000*3^B ∧ 10000*3^B ≤ 10243*2^a

def Entre (m r n : ℕ) : Prop :=
  61*(2^n*m) < 64*r ∧ r < 2^n*m

theorem comparacion (p : Control h m) (q : Control L r) (e : Alineados m B h r L) :
    10000*2^L*m ≤ 10241*3^B*2^h*r ∧
    10000*3^B*2^h*r ≤ 10241*2^L*m := by
  obtain ⟨s,w⟩ := e
  have u := BasesPadres.cota h m
  have v := BasesPadres.cota L r
  unfold Control at p q
  rw [s,w,pow_add] at v q
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0<3^peso h m by positivity)
    have b := Nat.mul_le_mul_left (10000*2^L) u
    have c := Nat.mul_le_mul_left (2^h) q
    linarith only [b,c]
  · apply Nat.le_of_mul_le_mul_left _ (show 0<3^peso h m by positivity)
    have b := Nat.mul_le_mul_left (10000*2^h) v
    have c := Nat.mul_le_mul_left (2^L) p
    linarith only [b,c]

theorem anteriores (a : Admite m h J) : Inicial h m := by
  intro i hi v
  exact a i hi 0 (Nat.zero_le _) (by simpa using v.symm)

theorem origen (f : Altos) (hm : 2^71≤m) (no : ¬ Menor m H J)
    (hh : h≤H) (p : Admite m h J) : Control h m := by
  apply f _ _ (anteriores p)
  intro i hi
  apply hm.trans
  by_contra! b
  exact no ⟨iterar i m,BasesPadres.positivo i m (by omega),b,i,by omega,0,
    Nat.zero_le _,rfl⟩

theorem visitante (f : Altos) (hm : 2^71≤m) (no : ¬ Menor m H J)
    (hh : h≤H) (hr : 0<r) (p : Sitio m J r B h L) : Control L r := by
  apply f _ _ p.2.2.1
  intro i hi
  apply hm.trans
  by_contra! b
  have v := p.2.1
  exact no ⟨iterar i r,BasesPadres.positivo i r hr,b,h,hh,L-i,by omega,
    by rw [←Salidas.sumar,show i+(L-i)=L by omega]; exact p.2.2.2.1⟩

theorem banda (p : Control h m) (q : Control L r) (e : Alineados m B h r L)
    (g : m<r) (fb : Fase B) : ∃ n, 0<n ∧ n≤L ∧ Entre m r n := by
  obtain ⟨a,low,high⟩ := fb
  obtain ⟨u,v⟩ := comparacion p q e
  have hr : 0<r := by omega
  have f : 2^(a+h)*r < 2^L*m := by
    have z := Nat.mul_lt_mul_of_pos_right low (show 0<2^h*r by positivity)
    rw [pow_add]
    linarith only [z,v]
  have d : a+h<L := by
    by_contra! b
    have t := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) b) g.le
    exact f.not_ge t
  have z := Nat.mul_le_mul_right (2^h*r) high
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le d.le
  refine ⟨n,by omega,by omega,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=2^(a+h))
    have t : 0<2^a*2^h*r := by positivity
    rw [pow_add]
    rw [hn,pow_add _ (a+h),pow_add] at u
    linarith only [t,u,z]
  · rw [hn,pow_add _ (a+h),mul_assoc] at f
    exact Nat.lt_of_mul_lt_mul_left f

theorem delta (u : 350000*2^L ≤ 368676*3^B*2^h)
    (v : 350000*3^B*2^h ≤ 368676*2^L) :
    B=0 ∧ L=h ∨ 12≤B ∧ h+19≤L := by
  have d : h≤L := by
    by_contra! n
    have hi := Nat.pow_le_pow_right (by decide : 0<2) n
    rw [pow_succ] at hi
    have t := Nat.le_mul_of_pos_left (2^h) (show 0<3^B by positivity)
    have j : 0<2^L := by positivity
    linarith only [hi,v,t,j]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le d
  have a : 350000*2^k ≤ 368676*3^B := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^h by positivity)
    rw [pow_add] at u
    linarith only [u]
  have c : 350000*3^B ≤ 368676*2^k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^h by positivity)
    rw [pow_add] at v
    linarith only [v]
  by_cases p : 12≤B
  · have z : 19≤k := by
      by_contra! e
      have x := Nat.pow_le_pow_right (by decide : 0<3) p
      have y := Nat.pow_le_pow_right (by decide : 0<2) (show k≤18 by omega)
      linarith only [c,x,y]
    exact Or.inr ⟨p,by omega⟩
  have e : k<19 := by
    by_contra! z
    have x := Nat.pow_le_pow_right (by decide : 0<3) (show B≤11 by omega)
    have y := Nat.pow_le_pow_right (by decide : 0<2) z
    linarith only [a,x,y]
  have tabla : ∀ b : Fin 12, ∀ t : Fin 19,
      350000*2^t.val ≤ 368676*3^b.val →
      350000*3^b.val ≤ 368676*2^t.val → b.val=0 ∧ t.val=0 := by decide
  have u := tabla ⟨B,by omega⟩ ⟨k,e⟩ a c
  change B=0 ∧ k=0 at u
  exact Or.inl ⟨u.1,by omega⟩

theorem cerca (p : Control h m) (q : Control L r) (e : Alineados m B h r L)
    (hr : 0<r) (a : 35*r≤36*m) (b : 35*m≤36*r) :
    B=0 ∧ L=h ∨ 12≤B ∧ h+19≤L := by
  obtain ⟨u,v⟩ := comparacion p q e
  apply delta
  · apply Nat.le_of_mul_le_mul_left _ (show 0<m by omega)
    have s := Nat.mul_le_mul_left (10241*3^B*2^h) a
    linarith only [s,u]
  · apply Nat.le_of_mul_le_mul_left _ hr
    have s := Nat.mul_le_mul_left (10241*2^L) b
    linarith only [s,v]

end BandasPrecio
#print axioms BandasPrecio.banda
#print axioms BandasPrecio.cerca
