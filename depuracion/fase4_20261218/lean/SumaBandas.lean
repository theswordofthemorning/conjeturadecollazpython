import BandasPrecio

/- Se conserva la resta del extremo superior en la suma telescópica.
   Se reúnen después las bandas con techos 2m,4m,8m,... -/
namespace SumaBandas
open Finset Salidas CuentaRamas PrimeraAfin PanelAfin BandasPrecio
open scoped Classical
variable {m H J A N K n u L B j M : ℕ} {s : Finset ℕ}

theorem intervalo (H J N A n : ℕ) (hm : 3≤m) (s : Finset ℕ) (hn : 3^J ∣ N) :
    (2*K+3)*(2*(K+n)+3)*
      (∑ b ∈ s, casos N (fun t => Franja m b H J K n (A+t))) ≤ n*((m+3)^2*N) := by
  induction n generalizing K with
  | zero =>
    rw [sum_eq_zero]
    · simp
    intro b _
    apply ninguna
    rintro t _ ⟨u,_,_,_⟩
    omega
  | succ n ih =>
    have e :
        (∑ b ∈ s, casos N (fun t => Franja m b H J K (n+1) (A+t))) ≤
        (∑ b ∈ s, casos N (fun t => Marca m b H J (2*K+1) (A+t))) +
        (∑ b ∈ s, casos N (fun t => Franja m b H J (K+1) n (A+t))) := by
      rw [←sum_add_distrib]
      apply sum_le_sum
      intro b _
      apply CuentaRamas.union
      rintro t _ ⟨u,a,c,d⟩
      by_cases f : u=K
      · exact f ▸ Or.inl d
      · exact Or.inr ⟨u,by omega,by omega,d⟩
    have a := Nat.mul_le_mul_left (2*(K+n+1)+3) (sola H J K N A hm s hn)
    have d := Nat.mul_le_mul_left (2*K+3) (ih (K:=K+1))
    have z := Nat.mul_le_mul_left ((2*K+3)*(2*K+5)*(2*(K+n+1)+3)) e
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*K+5 by omega)
    linarith only [a,d,z]

def EnBanda (m B H J j t : ℕ) : Prop :=
  ∃ r, r%2=1 ∧ Entre m r j ∧ Marca m B H J r t

theorem extremos (alto : 4096≤M) :
    201*M*(M/2 - 61*M/128) ≤ 5*((2*(61*M/128)+3)*(2*(61*M/128+(M/2-61*M/128))+3)) := by
  have a : 128*(M/2-61*M/128)≤3*M+128 := by omega
  have b : 61*M≤64*(2*(61*M/128)+3) := by omega
  have c : M≤2*(61*M/128+(M/2-61*M/128))+3 := by omega
  have i := Nat.mul_le_mul_left (201*M) a
  have k := Nat.mul_le_mul b c
  have l := Nat.mul_le_mul_left M alto
  linarith only [i,k,l,Nat.zero_le M]

theorem una (hm : 4096≤m) (H J N A j : ℕ) (s : Finset ℕ) (hn : 3^J ∣ N) :
    201*(2^j*m)*(∑ b ∈ s, casos N (fun t => EnBanda m b H J j (A+t))) ≤ 5*((m+3)^2*N) := by
  let M := 2^j*m
  let K := 61*M/128
  let n := M/2-K
  have u :
      (∑ b ∈ s, casos N (fun t => EnBanda m b H J j (A+t))) ≤
      ∑ b ∈ s, casos N (fun t => Franja m b H J K n (A+t)) := by
    apply sum_le_sum
    intro b _
    apply incluir
    rintro t _ ⟨r,odd,⟨p,q⟩,v⟩
    obtain ⟨i,hi,L,w,z⟩ := v
    refine ⟨r/2,by unfold K M;omega,by unfold n K M;omega,?_⟩
    rw [show 2*(r/2)+1=r by omega]
    exact ⟨i,hi,L,w,z⟩
  let Z := (2*K+3)*(2*(K+n)+3)
  have a : 201*M*n≤5*Z := extremos (hm.trans (Nat.le_mul_of_pos_left m (by positivity)))
  have v := intervalo (K:=K) H J N A n (show 3≤m by omega) s hn
  have b := Nat.mul_le_mul_left (201*M) v
  have c := Nat.mul_le_mul_right ((m+3)^2*N) a
  have d := Nat.mul_le_mul_left (Z*(201*M)) u
  apply Nat.le_of_mul_le_mul_left _ (show 0<Z by unfold Z; positivity)
  change 201*M*(Z*_) ≤ _ at b
  change Z*(201*M*_) ≤ _
  linarith only [b,c,d]

def Serie (m B H J d n t : ℕ) : Prop :=
  ∃ j, d<j ∧ j≤d+n ∧ EnBanda m B H J j t

theorem serie (hm : 4096≤m) (H J N A d n : ℕ) (s : Finset ℕ) (hn : 3^J ∣ N) :
    201*(2^d*m)*(∑ b ∈ s, casos N (fun t => Serie m b H J d n (A+t))) ≤
       5*((m+3)^2*N) := by
  induction n generalizing d with
  | zero =>
    rw [sum_eq_zero]
    · simp
    intro b _
    apply ninguna
    rintro t _ ⟨j,_,_,_⟩
    omega
  | succ n ih =>
    have e :
        (∑ b ∈ s, casos N (fun t => Serie m b H J d (n+1) (A+t))) ≤
        (∑ b ∈ s, casos N (fun t => EnBanda m b H J (d+1) (A+t))) +
        (∑ b ∈ s, casos N (fun t => Serie m b H J (d+1) n (A+t))) := by
      rw [←sum_add_distrib]
      apply sum_le_sum
      intro b _
      apply CuentaRamas.union
      rintro t _ ⟨j,a,c,f⟩
      by_cases g : j=d+1
      · exact Or.inl (g ▸ f)
      · exact Or.inr ⟨j,by omega,by omega,f⟩
    have a := una hm H J N A (d+1) s hn
    have b := ih (d+1)
    have c := Nat.mul_le_mul_left (201*(2^(d+1)*m)) e
    rw [pow_succ] at a b c
    linarith only [a,b,c]

theorem caben (alt : Altos) (hm : 2^71≤m) (no : ¬ Menor m H J)
    (hb : 0<B) (fb : Fase B) {t : ℕ} (z : PasaFila m B H J t) :
    Serie m B H J 0 J t := by
  obtain ⟨u,lo,_,h,hh,L,w,f⟩ := marca (by omega) no hb z
  obtain ⟨n,a,b,v⟩ := BandasPrecio.banda (origen alt hm no hh w.1)
    (visitante alt hm no hh (by omega) w) w.2.2.2 (by omega) fb
  have hi := w.2.1
  exact ⟨n,a,by omega,2*u+1,by omega,v,h,hh,L,w,f⟩

theorem coste (alt : Altos) (hm : 2^71≤m) (no : ¬ Menor m H J)
    (hs : ∀ b∈s, 0<b ∧ Fase b) (hn : 3^J ∣ N) :
    40*total m H J N A s ≤ m*N := by
  have e : total m H J N A s ≤
      ∑ b ∈ s, casos N (fun t => Serie m b H J 0 J (A+t)) := by
    apply sum_le_sum
    intro b hb
    apply incluir
    intro t _ z
    exact caben alt hm no (hs b hb).1 (hs b hb).2 z
  have a := serie (show 4096≤m by omega) H J N A 0 J s hn
  rw [pow_zero,one_mul] at a
  have v := (Nat.mul_le_mul_left (201*m) e).trans a
  have p : 200*(m+3)^2 ≤ 201*m^2 := by
    have z : 4096≤m := by omega
    linarith only [Nat.mul_le_mul_left m z,z]
  apply Nat.le_of_mul_le_mul_left _ (show 0<201*m by omega)
  linarith only [v,Nat.mul_le_mul_right N p]

theorem localiza (alt : Altos) (hm : 2^71≤m) (hs : ∀ b∈s, 0<b ∧ Fase b)
    (hn : 3^J ∣ N) (g : m*N < 40*total m H J N A s) : Menor m H J := by
  by_contra neg
  exact g.not_ge (coste alt hm neg hs hn)

theorem mayoria (alt : Altos) (hm : 2^71≤m) (hs : ∀ b∈s, 0<b ∧ Fase b)
    (hn : 3^J ∣ N) (card : m≤20*#s) (g : #s*N < 2*total m H J N A s) :
    Menor m H J :=
  localiza alt hm hs hn (by linarith only [Nat.mul_le_mul_right N card,g])

end SumaBandas
#print axioms SumaBandas.intervalo
#print axioms SumaBandas.coste
#print axioms SumaBandas.mayoria
