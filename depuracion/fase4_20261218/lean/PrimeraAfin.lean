import CuentaAfin

/- Se prueba la visita al centro y en la palabra trasladada.
   Primera pide que la palabra sin trasladar no haya pasado
   antes por el valor final. La visita al centro puede tener
   longitud cero y puede culminar en 1. -/
namespace PrimeraAfin
open Salidas Reinicios Cota CuentaAfin CitasProporcionales
variable {x y i L l D r M v m k t h j B J : ℕ}

def Primera (D M y : ℕ) : Prop :=
  ∀ i l, D=i+l → 0<l →
    3^peso l (iterar i M)*iterar i M + 2^l*y ≠
    3^peso l (iterar i M)*y + 2^l*iterar D M

def Inicial (L r : ℕ) : Prop :=
  ∀ i<L, iterar i r ≠ iterar L r

def Admite (m h J : ℕ) : Prop :=
  ∀ i<h, ∀ j≤J, iterar (h+j) m ≠ iterar i m

theorem retiro_primero (p : Primera (i+L) M y) : Primera L (iterar i M) y := by
  intro a b d hb
  rw [←Salidas.sumar,←Salidas.sumar]
  exact p _ _ (by omega) hb

theorem traduccion (L r v : ℕ) :
    Primera L (r+2^L*v) (iterar L r) ↔ Inicial L r := by
  have eq (a b : ℕ) (d : L=a+b) :
      3^peso b (iterar a (r+2^L*v))*iterar a (r+2^L*v) + 2^b*iterar L r =
      3^peso b (iterar a (r+2^L*v))*iterar L r + 2^b*iterar L (r+2^L*v) ↔
      iterar a r = iterar L r := by
    have e : iterar a (r+2^L*v)=iterar a r+2^b*(3^peso a r*v) := by
      rw [d,pow_add,mul_assoc,(alzar _ _ _).1]
      ring
    have f : peso L r=peso a r+peso b (iterar a r) := by rw [d,sumaPeso]
    rw [(alzar _ _ _).1,e,(alzar _ _ _).2,f,pow_add 3]
    constructor
    · intro h
      apply Nat.eq_of_mul_eq_mul_left (show 0<3^peso b (iterar a r) by positivity)
      linarith only [h]
    · intro h
      have u := congrArg (fun k => 3^peso b (iterar a r)*k) h
      linarith only [u]
  constructor
  · intro a i hi
    exact mt (eq i (L-i) (by omega)).mpr (a i _ (by omega) (by omega))
  · intro a i l d hl
    exact mt (eq _ _ d).mp (a i (by omega))

theorem tramo (e : iterar i M=r+2^L*v) (a : iterar L r=y) :
    Gana (i+L) M m y 1 ↔ Gana i M m r 1 := by
  rw [Gana,Gana,sumaPeso,Salidas.sumar,e,(alzar _ _ _).1,(alzar _ _ _).2,
      a,pow_add,pow_add]
  constructor
  · intro g
    apply Nat.lt_of_mul_lt_mul_left (a:=3^peso L r)
    linarith only [g]
  · intro g
    have u := Nat.mul_lt_mul_of_pos_left g (show 0<3^peso L r by positivity)
    linarith only [u]

theorem directa (e : M=r+2^L*v) (a : iterar L r=y) :
    Gana L M m y 1 ↔ r<m := by
  have h := tramo (i:=0) (show iterar 0 M=r+2^L*v from e) (m:=m) a
  rw [zero_add] at h
  rw [h,Gana,peso,iterar,pow_zero,pow_zero]
  omega

theorem radio (g : Gana i M m r 1) (hi : i≤J) : r<3^J*(m+1) := by
  have a : 3^peso i M ≤ 3^J :=
    Nat.pow_le_pow_right (by decide) ((tope _ _).trans hi)
  have b : 3^i ≤ 3^J := Nat.pow_le_pow_right (by decide) hi
  have e := ImparesSocio.altos i M
  have d := Nat.le_mul_of_pos_left r (show 0<2^i by positivity)
  unfold Gana at g
  linarith only [g,b,e,d,Nat.mul_le_mul_right m a,Nat.zero_le (2^i)]

theorem centro (p : Primera D M y) (hy : 0<y) (hk : 0<k)
    (e : iterar D M=y+3^k*t) (g : Gana D M m y 1)
    (lo : ∀ L≤D, ∀ r, 0<r → iterar L r=y → m≤r) :
    ∃ i L r, D=i+L ∧ r%2=1 ∧ iterar L r=y ∧ peso L r=k ∧
      iterar i M=r+2^L*t ∧ Inicial L r ∧ Gana i M m r 1 := by
  have more : k < peso D M := by
    by_contra! z
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le z
    rw [hd,pow_add,mul_assoc,add_comm] at e
    obtain ⟨r,hr,_,he⟩ := ImparesSocio.retiro e
    have pos : 0<r := by
      by_contra! a
      rw [show r=0 by omega,cero] at he
      omega
    exact ((directa hr he).mp g).not_ge (lo D (Nat.le_refl _) r pos he)
  obtain ⟨i,L,hD,hl,ho,hw⟩ := corta_impar hk more.le
  subst D
  rw [Salidas.sumar,add_comm,←hw] at e
  obtain ⟨r,hr,hp,he⟩ := ImparesSocio.retiro e
  have hodd : r%2=1 := by
    cases L with
    | zero => omega
    | succ L => rw [hr,pow_succ',mul_assoc] at ho; omega
  have u := retiro_primero p
  rw [hr,←he] at u
  exact ⟨i,L,r,rfl,hodd,he,hp.trans hw,hr,(traduccion _ _ _).mp u,(tramo hr he).mp g⟩

def Sitio (m J r B h L : ℕ) : Prop :=
  Admite m h J ∧ L≤J ∧ Inicial L r ∧ Alineados m B h r L

theorem ordenado {b c : ℕ} (p : Sitio m J r b h L) (q : Sitio m J r c i j)
    (a : h ≤ i) : b=c := by
  have vieja := p.2.2.1
  have valor := p.2.2.2.1
  obtain ⟨_,l,_,e,w⟩ := p
  obtain ⟨adm,_,ini,f,v⟩ := q
  have z : L≤j := by
    by_contra! u
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u.le
    rw [Salidas.sumar,f,←Salidas.sumar] at e
    rcases a.eq_or_lt with d|d
    · subst h
      exact vieja j u (f.trans valor.symm)
    · exact adm h d k (by omega) e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le z
  have u : h+k=i := by
    rcases lt_trichotomy (h+k) i with d|d|d
    · have x : iterar (h+k) m=iterar i m := by
        rw [Salidas.sumar,←e,←Salidas.sumar,f]
      exact False.elim (adm (h+k) d 0 (by omega) (by simpa using x.symm))
    · exact d
    · apply False.elim
      apply ini (L+(i-h)) (by omega)
      rw [Salidas.sumar,e,←Salidas.sumar,show h+(i-h)=i by omega,f]
  subst i
  rw [sumaPeso,e,sumaPeso] at v
  omega

theorem unico {b c : ℕ} (p : Sitio m J r b h L) (q : Sitio m J r c i j) : b=c := by
  rcases Nat.le_total h i with a|a
  · exact ordenado p q a
  · exact (ordenado q p a).symm

end PrimeraAfin
#print axioms PrimeraAfin.traduccion
#print axioms PrimeraAfin.tramo
#print axioms PrimeraAfin.centro
#print axioms PrimeraAfin.unico
