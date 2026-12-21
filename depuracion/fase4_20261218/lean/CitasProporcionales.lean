import CentroSocio

/- Para un mismo desplazamiento ternario B el peso final permite
   reconocer un centro. El desfase del centro no depende de la fecha
   en que se reconoce. Se incluyen los ciclos y el paso desde 1. -/
namespace CitasProporcionales
open Salidas Reinicios Cota
variable {k H h j x y Y r D L l i t a M B m : ℕ}

def Alineados (m B h r L : ℕ) : Prop :=
  iterar L r=iterar h m ∧ peso L r=peso h m+B

theorem todo_par (h : peso i x=0) : 2^i*iterar i x=x := by
  induction i generalizing x with
  | zero => simp [iterar]
  | succ i ih =>
    simp only [peso] at h
    have e : 2*T x=x := by
      rw [T, ite_eq_left (show x%2=0 by omega)]
      omega
    rw [pow_succ',iterar,mul_assoc,ih (by omega),e]

theorem mismo_sitio (hx : 0<x) (e : iterar i x=iterar j x)
    (p : peso i x=peso j x) : i=j := by
  suffices ∀ a b, iterar a x=iterar b x → peso a x=peso b x → a≤b → a=b by
    rcases Nat.le_total i j with h|h
    · exact this _ _ e p h
    · exact (this _ _ e.symm p.symm h).symm
  intro a b eq w hab
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [sumaPeso] at w
  rw [Salidas.sumar] at eq
  have c := todo_par (show peso d (iterar a x)=0 by omega)
  rw [←eq] at c
  have u := Nat.eq_of_mul_eq_mul_right (BasesPadres.positivo a x hx)
    (c.trans (one_mul _).symm)
  cases d with
  | zero => rfl
  | succ d => rw [pow_succ] at u; omega

theorem desfase (hr : 0<r) (p : Alineados m B h r L) (q : Alineados m B i r j) :
    L+i=j+h := by
  obtain ⟨e,w⟩ := p
  obtain ⟨f,v⟩ := q
  apply mismo_sitio hr
  · rw [Salidas.sumar,Salidas.sumar,e,f,←Salidas.sumar,←Salidas.sumar,add_comm h]
  · have a := sumaPeso h i m
    have b := sumaPeso i h m
    rw [add_comm i h] at b
    rw [sumaPeso,sumaPeso,e,f]
    omega

theorem peso_unico (hm : Function.Injective fun i => iterar i m)
    (p : Alineados m B h r L) (q : Alineados m k i r j) : B=k := by
  obtain ⟨e,w⟩ := p
  obtain ⟨f,v⟩ := q
  have eq : iterar (h+j) m=iterar (i+L) m := by
    rw [Salidas.sumar,Salidas.sumar,←e,←f,←Salidas.sumar,←Salidas.sumar,add_comm j]
  have d : h+j=i+L := hm eq
  have a := sumaPeso h j m
  rw [d,sumaPeso,←e,←f] at a
  have b := sumaPeso L j r
  rw [add_comm L,sumaPeso] at b
  omega

theorem corta_impar (hk : 0<k) (hp : k≤peso D M) :
    ∃ i L, D=i+L ∧ 0<L ∧ (iterar i M)%2=1 ∧ peso L (iterar i M)=k := by
  induction D generalizing M with
  | zero => rw [peso] at hp; omega
  | succ D ih =>
    by_cases c : k≤peso D (T M)
    · obtain ⟨i,L,he,hl,ho,hw⟩ := ih c
      exact ⟨i+1,L,by omega,hl,ho,hw⟩
    · rw [peso] at hp
      exact ⟨0,D+1,by simp,by omega,by rw [iterar];omega,by rw [iterar,peso];omega⟩

theorem estricto (h : 0<peso i x) :
    3^peso i x*x < 2^i * iterar i x := by
  induction i generalizing x with
  | zero => rw [peso] at h; omega
  | succ i ih =>
    rw [peso] at h
    rw [peso,iterar,pow_add,pow_succ']
    by_cases p : x%2=0
    · have e : 2*T x=x := by rw [T,ite_eq_left p];omega
      have f := Nat.mul_lt_mul_of_pos_left (ih (x:=T x) (by omega)) (by decide : 0<2)
      rw [p,pow_zero,one_mul]
      calc
        _ = 2*(3^peso i (T x)*T x) := by rw [mul_left_comm 2, e]
        _ < _ := by rw [mul_assoc 2]; exact f
    · have e : 3*x < 2*T x := by rw [T,ite_eq_right p]; omega
      have f := BasesPadres.cota i (T x)
      rw [show x%2=1 by omega,pow_one]
      calc
        _ = 3^peso i (T x)*(3*x) := by ring
        _ < 3^peso i (T x)*(2*T x) := Nat.mul_lt_mul_of_pos_left e (by positivity)
        _ = 2*(3^peso i (T x)*T x) := mul_left_comm _ _ _
        _ ≤ _ := by rw [mul_assoc 2 (2^i)];exact Nat.mul_le_mul_left 2 f

theorem cero (i : ℕ) : iterar i 0=0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem todo_positivo (hy : 1 < iterar D r) :
    3^peso D r < 2^D * iterar D r := by
  by_cases h : 0<peso D r
  · have b : 1≤r := ImparesSocio.no_cero h
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ b) (estricto h)
  · rw [show peso D r=0 by omega,pow_zero]
    exact hy.trans_le (Nat.le_mul_of_pos_left _ (by positivity))

theorem hace_falta (hy : 1<y) (e : iterar D M=y+3^k*t)
    (g : 2^D*y ≤ 3^peso D M) : k<peso D M := by
  by_contra! p
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le p
  rw [hd,pow_add,mul_assoc,add_comm] at e
  obtain ⟨r,_,hw,he⟩ := ImparesSocio.retiro e
  rw [←hw,←he] at g
  exact (todo_positivo (hy.trans_eq he.symm)).not_ge g

theorem centro (hy : 1<y) (hk : 0<k)
    (e : iterar D M=y+3^k*t) (g : 2^D*y ≤ 3^peso D M) :
    ∃ i L r, D=i+L ∧ 0<L ∧ r%2=1 ∧ iterar L r=y ∧ peso L r=k ∧
      iterar i M=r+2^L*t ∧ 2^i*r ≤ 3^peso i M := by
  obtain ⟨i,L,hD,hl,ho,hw⟩ := corta_impar hk (hace_falta hy e g).le
  subst D
  rw [Salidas.sumar,add_comm,←hw] at e
  obtain ⟨r,hr,hp,he⟩ := ImparesSocio.retiro e
  have hodd : r%2=1 := by
    cases L with
    | zero => omega
    | succ L => rw [hr,pow_succ',mul_assoc] at ho; omega
  refine ⟨i,L,r,rfl,hl,hodd,he,hp.trans hw,hr,?_⟩
  rw [sumaPeso,hw,←he,pow_add,pow_add] at g
  have low := BasesPadres.cota L r
  rw [hp,hw] at low
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^k by positivity)
  calc
    _ = 2^i*(3^k*r) := by ring
    _ ≤ 2^i*(2^L*iterar L r) := Nat.mul_le_mul_left _ low
    _ ≤ _ := by rw [←mul_assoc];exact g

theorem fuerte (g : 2^D*y≤3^peso D M) : M*y ≤ iterar D M := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^D by positivity)
  calc
    _ = 2^D*y*M := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ g).trans (BasesPadres.cota D M)

theorem temprana (e : M*y ≤ iterar D M) (ht : 3^D*y < iterar D M) :
    2^D*y ≤ 3^peso D M := by
  by_contra! h
  have c := ImparesSocio.altos D M
  have d : (3^peso D M+1)*iterar D M ≤ 2^D*y*iterar D M :=
    Nat.mul_le_mul_right _ h
  have q : 2^D*y*iterar D M ≤ 3^peso D M*iterar D M + 3^D*y := by
    calc
      _ ≤ 2^D*(iterar D M+1)*y := by
          rw [mul_right_comm (2^D) y];gcongr;omega
      _ ≤ (3^peso D M*M+3^D)*y := Nat.mul_le_mul_right _ c
      _ = 3^peso D M*(M*y)+3^D*y := by ring
      _ ≤ _ := by gcongr
  rw [add_mul,one_mul] at d
  omega

theorem desplaza (a : h≤H) (m B t : ℕ) :
    iterar h (m+2^H*3^B*t) = iterar h m+3^(peso h m+B)*(2^(H-h)*t) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_sub_cancel_left,pow_add, mul_assoc, mul_assoc,(alzar _ _ _).1,pow_add]
  ring

theorem menor (hm : 1<m) (a : h≤H)
    (e : iterar D M=iterar h (m+2^H*3^B*t)) (he : M*iterar h m ≤ iterar D M) :
    M*m ≤ m+2^H*3^B*t ∧ M<m+2^H*3^B*t := by
  have hp := BasesPadres.positivo h m (by omega)
  rw [e,desplaza a] at he
  have c : M*m ≤ m+2^H*3^B*t := by
    apply Nat.le_of_mul_le_mul_left _ hp
    have low := BasesPadres.cota h m
    calc
      _ = M*iterar h m*m := by ring
      _ ≤ (iterar h m+3^(peso h m+B)*(2^(H-h)*t))*m := Nat.mul_le_mul_right _ he
      _ = iterar h m*m+(3^peso h m*m)*(3^B*2^(H-h)*t) := by rw [pow_add];ring
      _ ≤ iterar h m*m+(2^h*iterar h m)*(3^B*2^(H-h)*t) := by gcongr
      _ = _ := by
        conv => rhs; rw [←Nat.add_sub_of_le a, pow_add]
        ring
  have d := Nat.mul_le_mul_left M (show 2≤m by omega)
  exact ⟨c,by omega⟩

end CitasProporcionales
#print axioms CitasProporcionales.desfase
#print axioms CitasProporcionales.peso_unico
#print axioms CitasProporcionales.centro
#print axioms CitasProporcionales.fuerte
#print axioms CitasProporcionales.temprana
#print axioms CitasProporcionales.menor
