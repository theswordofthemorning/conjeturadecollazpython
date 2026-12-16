/- Verificador de aislamiento para una progresión k+P*u. -/
import PasoTreintaCuatro

namespace VerificarPrefijo
open Salidas RachaDerecha EntradaDirecta GrafoAnteriores

def fuera (k P a b : Nat) : Bool :=
  ((9*k+2<a && 9*P≤b) || (b%9==0 && a%9!=2) || (b%3==0 && a%3!=2)) &&
  ((81*k+20≤a && 81*P≤b) || (b%81==0 && a%81!=20) ||
    (b%27==0 && a%27!=20) || (b%9==0 && a%9!=2) || (b%3==0 && a%3!=2))

def alto (k P a b d : Nat) : Bool :=
  3^d*(81*k+20)<2^d*(a+1) && 3^d*(81*P)≤2^d*b

def seguro (k P : Nat) : Nat → Nat → Nat → Bool
  | 0,a,b => fuera k P a b
  | d+1,a,b => alto k P a b (d+1) ||
      (fuera k P a b && b%3==0 && seguro k P d (2*a) (2*b) &&
       (a%3!=2 || seguro k P d ((2*a-1)/3) (2*b/3)))

def comprobar (k P H : Nat) : Nat → Nat → Nat → Bool
  | 0,a,b => seguro k P H a b && 9*k+2<12*(a+1) && 9*P≤12*b
  | n+1,a,b => seguro k P H a b && 9*k+2<12*(a+1) && 9*P≤12*b && b%2==0 &&
      comprobar k P H n (T a) ((if a%2==0 then b else 3*b)/2)

def completo (k P H : Nat) := comprobar k P H H (81*k+20) (81*P)

theorem modular {a b m r : Nat} (g : b%m=0) (h : a%m≠r) (u : Nat) :
    (a+b*u)%m≠r := by
  rw [Nat.add_mod,Nat.mul_mod,g,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]; exact h

theorem excluir {k P a b : Nat} (h : fuera k P a b=true) (u : Nat) :
    ¬Sitio (k+P*u) (a+b*u) := by
  simp only [fuera,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    bne_iff_ne] at h
  rintro (⟨l,p,e⟩|⟨l,p,e⟩)
  · rcases h.1 with (⟨v,w⟩|⟨v,w⟩)|⟨v,w⟩
    · have g := Nat.mul_le_mul_right u w
      rw [Nat.mul_assoc] at g
      omega
    · have := modular v w u; omega
    · have := modular v w u; omega
  · rcases h.2 with (((⟨v,w⟩|⟨v,w⟩)|⟨v,w⟩)|⟨v,w⟩)|⟨v,w⟩
    · have g := Nat.mul_le_mul_right u w
      rw [Nat.mul_assoc] at g
      omega
    · have := modular v w u; omega
    · have := modular v w u; omega
    · have := modular v w u; omega
    · have := modular v w u; omega

theorem exceso {k P d a b j A : Nat} (h : alto k P a b d=true) (u : Nat)
    (g : Sitio (k+P*u) A) (p : j≤d) : iterar j A≠a+b*u := by
  simp only [alto,Bool.and_eq_true,decide_eq_true_eq] at h
  have m := Nat.mul_le_mul_right u h.2
  have l : 3^d*(81*(k+P*u)+20)<2^d*(a+b*u+1) := by
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc (2^d)] at m
    rw [Nat.mul_add 81,Nat.add_right_comm _ _ 20,Nat.add_right_comm a _ 1,
        Nat.mul_add (3^d),Nat.mul_add (2^d)]
    omega
  have v : A+1≤81*(k+P*u)+20 := by rcases g with ⟨x,f,e⟩|⟨x,f,e⟩ <;> omega
  obtain ⟨n,r⟩ := Nat.exists_eq_add_of_le p
  have e := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) n) (cota j A)
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,Nat.add_comm n j,← r] at e
  intro w
  rw [w] at e
  exact Nat.not_le_of_gt l (Nat.le_trans e (Nat.mul_le_mul_left _ v))

theorem certificado {k P d a b : Nat} (h : seguro k P d a b=true) (u : Nat)
    {j A : Nat} (g : Sitio (k+P*u) A) (p : j≤d) : iterar j A≠a+b*u := by
  induction d generalizing a b j with
  | zero =>
    rw [show j=0 by omega]
    intro e
    exact excluir h u (by rw [← e]; exact g)
  | succ d ih =>
    simp only [seguro,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at h
    rcases h with v|⟨⟨⟨f,z⟩,l⟩,r⟩
    · exact exceso v u g p
    cases j with
    | zero =>
      intro e
      exact excluir f u (by rw [← e]; exact g)
    | succ j =>
      intro e
      rw [sumar j 1] at e
      change T (iterar j A)=a+b*u at e
      unfold T at e
      split at e
      · apply ih l (j:=j) (by omega)
        rw [Nat.mul_assoc]; omega
      · have t : b=3*(b/3) := by omega
        have d1 : b*u=3*((b/3)*u) := by rw [← Nat.mul_assoc,← t]
        have d2 : 2*b/3=2*(b/3) := by omega
        apply ih (a:=(2*a-1)/3) (b:=2*b/3) (j:=j) (r.resolve_left (by omega)) (by omega)
        rw [d2,Nat.mul_assoc]
        omega

theorem lectura {k P H n a b : Nat} (h : comprobar k P H n a b=true) (u : Nat)
    {i : Nat} (p : i≤n) :
    9*(k+P*u)+2<12*(iterar i (a+b*u)+1) ∧
    ∀ A j, Sitio (k+P*u) A → j≤H → iterar j A≠iterar i (a+b*u) := by
  have uno : ∀ s t, seguro k P H s t=true → 9*k+2<12*(s+1) → 9*P≤12*t →
      9*(k+P*u)+2<12*(s+t*u+1) ∧
      ∀ A j, Sitio (k+P*u) A → j≤H → iterar j A≠s+t*u := by
    intro s t h1 h2 h3
    have r := Nat.mul_le_mul_right u h3
    rw [Nat.mul_assoc,Nat.mul_assoc 12] at r
    exact ⟨by omega,fun _ _ g z => certificado h1 u g z⟩
  induction n generalizing i a b with
  | zero =>
    rw [show i=0 by omega]
    simp only [comprobar,Bool.and_eq_true,decide_eq_true_eq] at h
    exact uno _ _ h.1.1 h.1.2 h.2
  | succ n ih =>
    simp only [comprobar,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨v,w⟩,z⟩,e⟩,f⟩ := h
    cases i with
    | zero => exact uno _ _ v w z
    | succ i =>
      have m : b*u=2*((b/2)*u) := by
        rw [← Nat.mul_assoc,show 2*(b/2)=b by omega]
      have g : T (a+b*u)=T a+((if a%2==0 then b else 3*b)/2)*u := by
        unfold T
        have r : 3*b/2=3*(b/2) := by omega
        simp only [beq_iff_eq]
        by_cases p0 : a%2=0
        · rw [if_pos p0,if_pos p0,if_pos (by omega)]; omega
        · rw [if_neg p0,if_neg p0,if_neg (by omega),r,Nat.mul_assoc]; omega
      rw [abrir,g]
      simp only [beq_iff_eq]
      exact ih f (i:=i) (by omega)

theorem falla {k P H h : Nat} (e : completo k P H=true) (u : Nat) (l : h≤H) :
    let m := k+P*u
    Aislado m h ∧ ¬Conecta m h (9*m+2) (81*m+20) ∧ ¬BajoEnRed m h (81*m+20) := by
  have f := fun i (p : i≤H) => lectura (a:=81*k+20) (b:=81*P) e u p
  rw [show 81*k+20+81*P*u=81*(k+P*u)+20 by rw [Nat.mul_assoc]; omega] at f
  have g : Aislado (k+P*u) h := by
    rintro a j w t ⟨i,v,z⟩
    exact (f i (by omega)).2 a j w (by omega) z.symm
  have y : Prefijo (k+P*u) h (81*(k+P*u)+20) := ⟨0,Nat.zero_le h,rfl⟩
  refine ⟨g,?_,?_⟩
  · intro q
    exact g _ 0 (Or.inl ⟨_,Nat.le_refl _,rfl⟩) (Nat.zero_le h) ((componente g q).mpr y)
  · rintro ⟨z,c,_,p⟩
    obtain ⟨i,t,b⟩ := (componente g c).mp y
    have := (f i (by omega)).1
    omega

#print axioms certificado
#print axioms lectura
#print axioms falla
end VerificarPrefijo
