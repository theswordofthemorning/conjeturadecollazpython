import PrimeraAfin

/- Cota del número de prolongaciones que pasan la comparación afín
   cuando el propio origen carece de socio con los dos plazos dados.
   No hace falta una separación entre las potencias de tres. -/
namespace PanelAfin
open Finset Salidas Reinicios Cota CuentaRamas CitasProporcionales
open CuentaAfin PrimeraAfin
open scoped Classical
variable {B H J K m r N A t L h i : ℕ} {s : Finset ℕ}

def Menor (m H J : ℕ) : Prop :=
  ∃ r, 0<r ∧ r<m ∧ ∃ h≤H, ∃ L≤J, iterar L r=iterar h m

def PasaFila (m B H J t : ℕ) : Prop :=
  ∃ h≤H, Admite m h J ∧ ∃ D≤J, ∃ M, 0<M ∧
    iterar D M=iterar h (Mayoria.prolonga m B H t) ∧ Primera D M (iterar h m) ∧
    Gana D M m (iterar h m) 1

def Marca (m B H J r t : ℕ) : Prop :=
  ∃ h≤H, ∃ L, Sitio m J r B h L ∧
    Pasa m J r 1 (r+2^(L+(H-h))*t)

def Franja (m B H J K n t : ℕ) : Prop :=
  ∃ u, K≤u ∧ u<K+n ∧ Marca m B H J (2*u+1) t

theorem distinto (hb : 0<B) (a : Inicial L r) (e : Alineados m B h r L) : r≠m := by
  intro d
  subst r
  have z : h<L := by
    by_contra! g
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g
    have v := e.2
    rw [sumaPeso] at v
    omega
  exact a _ z e.1.symm

theorem marca (hm : 0<m) (lo : ¬ Menor m H J) (hb : 0<B) (a : PasaFila m B H J t) :
    ∃ u, (m+1)/2≤u ∧ u<3^J*(m+1) ∧ Marca m B H J (2*u+1) t := by
  obtain ⟨h,hh,ad,D,hd,M,_,e,p,g⟩ := a
  have no (L : ℕ) (hl : L≤D) (r : ℕ) (hr : 0<r) (q : iterar L r=iterar h m) : m≤r := by
    by_contra! d
    exact lo ⟨r,hr,d,h,hh,L,hl.trans hd,q⟩
  rw [Mayoria.prolonga,desplaza hh] at e
  obtain ⟨i,L,r,di,ho,ey,w,er,ini,z⟩ :=
    PrimeraAfin.centro p (BasesPadres.positivo h m hm) (show 0<peso h m+B by omega) e g no
  have hr := no L (by omega) r (by omega) ey
  have al : Alineados m B h r L := ⟨ey,w⟩
  have ne := distinto hb ini al
  have hi := PrimeraAfin.radio z (J:=J) (by omega)
  refine ⟨r/2,by omega,by omega,?_⟩
  rw [show 2*(r/2)+1=r by omega]
  exact ⟨h,hh,L,⟨ad,by omega,ini,al⟩,i,by omega,M,by rw [pow_add,mul_assoc];exact er,z⟩

theorem una (B H J A K N : ℕ) (hm : 3≤m) (hn : 3^J ∣ N) :
    (2*K+3)*(2*K+5)*casos N (fun t => Marca m B H J (2*K+1) (A+t)) ≤ (m+3)^2*N := by
  let r := 2*K+1
  by_cases v : ∃ h≤H, ∃ L, Sitio m J r B h L
  · obtain ⟨h,hh,L,p⟩ := v
    let c := 2^(L+(H-h))
    have ub := CuentaAfin.cuenta r J (r+c*A) N hm (show 0<1 by decide)
      (potencia_dos (L+(H-h))) hn
    have f : casos N (fun t => Marca m B H J r (A+t)) ≤
        casos N (fun t => Pasa m J r 1 (r+c*A+c*t)) := by
      apply incluir
      rintro t _ ⟨i,hi,j,q,e⟩
      have d := desfase (r:=r) (by unfold r;omega) p.2.2.2 q.2.2.2
      rw [show j+(H-i)=L+(H-h) by omega, mul_add _ A t,←add_assoc] at e
      exact e
    have mul : (2*K+3)*(2*K+5) ≤ (r+3*1)^2 := by unfold r;nlinarith
    rw [one_mul,mul_one] at ub
    exact (Nat.mul_le_mul mul f).trans ub
  · have h : casos N (fun t => Marca m B H J r (A+t))=0 := by
      apply ninguna
      rintro t _ ⟨h,hh,L,p,_⟩
      exact v ⟨h,hh,L,p⟩
    unfold r at h
    rw [h,mul_zero];omega

theorem sola (H J K N A : ℕ) (hm : 3≤m) (s : Finset ℕ) (hn : 3^J ∣ N) :
    (2*K+3)*(2*K+5)*
      (∑ b ∈ s, casos N (fun t => Marca m b H J (2*K+1) (A+t))) ≤ (m+3)^2*N := by
  by_cases z : ∃ b∈s, ∃ h L, Sitio m J (2*K+1) b h L
  · obtain ⟨b,hb,h,L,p⟩ := z
    rw [sum_eq_single_of_mem b hb]
    · exact una _ _ _ _ _ _ hm hn
    intro c _ ne
    apply ninguna
    rintro t _ ⟨i,_,j,q,_⟩
    exact ne (unico q p)
  · rw [sum_eq_zero]
    · simp
    intro b hb
    apply ninguna
    rintro t _ ⟨h,_,L,p,_⟩
    exact z ⟨b,hb,h,L,p⟩

theorem banda (H J N A n : ℕ) (hm : 3≤m) (s : Finset ℕ) (hn : 3^J ∣ N) :
    2*(2*K+3)*(∑ b ∈ s, casos N (fun t => Franja m b H J K n (A+t))) ≤ (m+3)^2*N := by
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
    have a := sola H J K N A hm s hn
    have d := Nat.mul_le_mul_left (2*K+3) (ih (K:=K+1))
    have z := Nat.mul_le_mul_left (2*(2*K+3)*(2*K+5)) e
    apply Nat.le_of_mul_le_mul_left _ (show 0<2*K+5 by omega)
    linarith only [a,d,z]

noncomputable def total (m H J N A : ℕ) (s : Finset ℕ) :=
  ∑ b ∈ s, casos N (fun t => PasaFila m b H J (A+t))

theorem conjunto (hm : 3≤m) (lo : ¬ Menor m H J) (hs : ∀ b∈s, 0<b) (hn : 3^J ∣ N) :
    2*(2*((m+1)/2)+3)*total m H J N A s ≤ (m+3)^2*N := by
  refine le_trans ?_ (banda (K:=(m+1)/2) H J N A (3^J*(m+1)) hm s hn)
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro b hb
  apply incluir
  intro t _ v
  obtain ⟨u,a,c,e⟩ := marca (by omega) lo (hs b hb) v
  exact ⟨u,a,by omega,e⟩

theorem mitad (hm : 3≤m) (lo : ¬ Menor m H J) (hs : ∀ b∈s, 0<b) (hn : 3^J ∣ N) :
    2*total m H J N A s ≤ (m+3)*N := by
  have a := conjunto (A:=A) hm lo hs hn
  apply Nat.le_of_mul_le_mul_left _ (show 0<m+3 by omega)
  calc
    _ = 2*(m+3)*total m H J N A s := by ring
    _ ≤ 2*(2*((m+1)/2)+3)*total m H J N A s := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (m+3)^2*N := a
    _ = _ := by ring

theorem localiza (hm : 3≤m) (hs : ∀ b∈s, 0<b) (hn : 3^J ∣ N)
    (g : (m+3)*N < 2*total m H J N A s) : Menor m H J := by
  by_contra neg
  exact g.not_ge (mitad hm neg hs hn)
end PanelAfin
#print axioms PanelAfin.marca
#print axioms PanelAfin.conjunto
#print axioms PanelAfin.localiza
