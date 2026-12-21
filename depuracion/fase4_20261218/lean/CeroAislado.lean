import FrentePositivo

/- Un cero después de bastantes unos conserva la ausencia de
   visitantes a todas las bandas a la precisión de partida. -/
namespace CeroAislado
open Salidas Reinicios PrecioLibre BandasLibres

theorem doble (h : Nat) : 2*2^h≤3^h+1 := by
  induction h with
  | zero => decide
  | succ h ih =>
    have :=Nat.pow_pos (n:=h) (by decide : 0<3)
    rw [Nat.pow_succ,Nat.pow_succ]
    omega

theorem zona {Z U h : Nat} (m : Z%3=2) (p : Z%2=0)
    (b : banda h (T Z) (T U)) :
    ∃ g, h=g+U%2 ∧ 3^g*(Z+1)≤U+1 ∧ U<3^g*(Z+1)+3^g := by
  obtain ⟨M,a,e,t⟩:=b
  have v : 2*(3^h*(T Z+1))=3^h*(Z+1)+3^h := by
    have r : 2*(T Z+1)=(Z+1)+1 := by unfold T; split <;> omega
    rw [Nat.mul_left_comm,r,Nat.mul_add,Nat.mul_one]
  have c : 2*(T U+M)=3^h*(Z+1)+3^h := by rw [t,v]
  have q:=doble h
  rcases Nat.mod_two_eq_zero_or_one U with u|u
  · have :=show 2*T U=U by unfold T; split <;> omega
    refine ⟨h,by omega,by omega,by omega⟩
  have z : 2*T U=3*U+1 := by unfold T; split <;> omega
  cases h with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at *
    omega
  | succ g =>
    refine ⟨g,by omega,?_⟩
    rw [@Nat.pow_succ' 3 g,Nat.mul_assoc] at c
    rw [@Nat.pow_succ' 3 g] at q
    omega

theorem salir {j w n Z x v u c s : Nat}
    (a : 2^j≤3^w) (prec : 3^u<2^(u+c+1)) (pares : j+c≤w+s)
    (sp : 0<s) (largo : 2^(n+s)<3^n) (pos : 0<n) (r : Z+1=3^n*v) (p : Z%2=0)
    (b : BandasLibres.libre (j+n) (w+n) u x Z) :
    BandasLibres.libre (j+n+1) (w+n) u x (T Z) := by
  have z : Z%3=2 := by
    have t : 3∣Z+1 := by
      rw [r]
      cases n with
      | zero => omega
      | succ n =>
        rw [@Nat.pow_succ' 3 n,Nat.mul_assoc]
        exact Nat.dvd_mul_right _ _
    omega
  rintro h V l ⟨d,y,k,i,t⟩
  subst V
  cases d with
  | zero =>
    have g:=t.1
    simp only [peso,Nat.pow_zero,Nat.one_mul,Nat.mul_one] at g
    have e : 2^(j+n+1)<3^(w+n) := by
      have v' : 2^(j+n+s)<2^j*3^n := by
        rw [Nat.add_assoc,Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_left largo (Nat.pow_pos (by decide))
      have h0:=Nat.mul_le_mul_right (3^n) a
      rw [←Nat.pow_add] at h0
      exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt
        (Nat.pow_le_pow_right (by decide) (by omega)) v') h0
    exact Nat.not_le_of_gt e (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) g)
  | succ d =>
    rw [sumar] at l
    obtain ⟨g,hg,l0,l1⟩:=zona (U:=iterar d y) z p l
    have e : peso (d+1) y=peso d y+iterar d y%2 := by
      rw [IntervaloVisita.suma]
      simp [peso]
    rw [e,hg,←Nat.add_assoc (w+n)] at t i
    have u0 : pase (j+n) (w+n+g) u x (iterar d y) :=
      ⟨d,y,rfl,by omega,precio_mas.mp t⟩
    by_cases v0 : iterar d y<3^g*(Z+1)
    · exact b g _ ⟨1,Nat.le_refl _,Nat.pow_pos (by decide),by omega⟩ u0
    obtain ⟨D,k⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt v0)
    have e0 : iterar d y=3^(n+g)*v+D := by
      rw [k,r,Nat.add_comm n,Nat.pow_add,Nat.mul_assoc]
    rw [e0] at u0
    exact FrentePositivo.evita a prec pares (Nat.le_of_lt largo) pos (by omega : D<3^g) u0

#print axioms zona
#print axioms salir

theorem racha {Z a n : Nat} (h : peso n Z=n) (r : 3^a∣Z+1) :
    3^(a+n)∣iterar n Z+1 := by
  induction n generalizing Z a with
  | zero => exact r
  | succ n ih =>
    have :=UltimoImpar.tope n (T Z)
    rw [peso] at h
    have p : Z%2=1 := by omega
    obtain ⟨b,g⟩:=r
    have q : ∀ a, 3^a%2=1 := by
      intro i
      induction i with
      | zero => decide
      | succ i hi => rw [Nat.pow_succ,Nat.mul_mod,hi]
    have b0 : b%2=0 := by
      have f:=congrArg (·%2) g
      rw [Nat.mul_mod,q] at f
      omega
    have m : 3^(a+1)∣T Z+1 := by
      refine ⟨b/2,?_⟩
      rw [Nat.pow_succ, Nat.mul_right_comm,Nat.mul_comm _ 3]
      have e : 3^a*b=2*(3^a*(b/2)) := by
        rw [Nat.mul_left_comm, show 2*(b/2)=b by omega]
      unfold T
      split <;> omega
    rw [show a+n.succ=a+1+n by omega,iterar]
    exact ih (by omega) m

theorem seguirAlto {j w : Nat} (a : 2^j<3^w) (l : Nat) : 2^(j+l)<3^(w+l) := by
  induction l with
  | zero => exact a
  | succ l ih => exact BandasLibres.alto ih

/-- Se descuentan a unos ya disponibles en la cabecera.
    El resto de la precisión no depende del tamaño del representante. -/
theorem bloque {j w Z x a l u c s : Nat}
    (alto : 2^(j+a)<3^(w+a)) (previo : 2^j≤3^w)
    (res : BandasLibres.libre (j+a) (w+a) u x Z)
    (prec : 3^u<2^(u+c+1)) (pares : j+c≤w+s) (sp : 0<s)
    (largo : 2^(a+l+s)<3^(a+l)) (z : 3^a∣Z+1)
    (h : peso l Z=l) (p : iterar l Z%2=0) :
    BandasLibres.libre (j+a+l+1) (w+a+l) u x (T (iterar l Z)) ∧
    2^(j+a+l+1)<3^(w+a+l) := by
  obtain ⟨v,r⟩:=racha h z
  have ed : 0<a+l := by
    apply Nat.pos_of_ne_zero
    intro b
    rw [b,Nat.pow_zero] at largo
    have :=Nat.pow_pos (n:=0+s) (by decide : 0<2)
    omega
  have g:=BandasLibres.unos res alto h
  rw [Nat.add_assoc j a l,Nat.add_assoc w a l] at g ⊢
  refine ⟨salir previo prec pares sp largo ed r p g,?_⟩
  have i:=Nat.mul_lt_mul_of_pos_left largo (Nat.pow_pos (n:=j) (by decide : 0<2))
  have b:=Nat.lt_of_lt_of_le i (Nat.mul_le_mul_right (3^(a+l)) previo)
  rw [←Nat.pow_add,←Nat.pow_add] at b
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) b

#print axioms racha
#print axioms bloque
end CeroAislado
