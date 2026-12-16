/- Longitud de las cadenas y relojes ordinarios de una reunión certificada. -/
import HuellaPrefijo
namespace RelojVecinas
open Salidas VecinasPrefijo HuellaPrefijo RachaVisitante

theorem larga {L n : Nat} (h : 3*L≤n) : 3^n*2^L≤4^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  have e := Nat.pow_le_pow_left (show 3^3*2≤4^3 by decide) L
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at e
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_right_comm]
  exact Nat.mul_le_mul e (Nat.pow_le_pow_left (by decide) _)

theorem longitud {a b n L : Nat} (g : 0<a) (l : a+1<2^L) (p : Camino a n b) :
    n≤3*L := by
  have h := (cota g p).2.1
  cases n with
  | zero => omega
  | succ n =>
    have t := h.resolve_left (by omega)
    rw [Nat.pow_succ',Nat.pow_succ',Nat.mul_assoc 3] at t
    by_cases w : 3*L≤n
    · have := larga w
      have := Nat.mul_lt_mul_of_pos_left (show a-1<2^L by omega)
        (show 0<3^n from Nat.pow_pos (by decide))
      omega
    omega

def Cita (a b u v r s : Nat) := ∃ i j, i≤u ∧ j≤v ∧ i≤j+r ∧ j≤i+s ∧ iterar i a=iterar j b

theorem pegar {a b c L n : Nat} (p : Cita a b (L+2) (L+2) 2 1)
    (q : Cita b c (L+2+2*n) (L+2+n) (2*n+1) (n+1)) :
    Cita a c (L+2+2*(n+1)) (L+2+(n+1)) (2*(n+1)+1) (n+1+1) := by
  obtain ⟨i,j,_,_,_,_,e⟩ := p
  obtain ⟨u,v,_,_,_,_,f⟩ := q
  refine ⟨i+(u-j),v+(j-u),by omega,by omega,by omega,by omega,?_⟩
  rw [sumar,sumar v,e,← sumar,← f,← sumar,show j+(u-j)=u+(j-u) by omega]

theorem exponente {a r u L : Nat} (l : a+1<2^L) (t : a+1=2^r*u) (o : u%2=1) :
    r<L := by
  by_cases h : L≤r
  · have w := Nat.pow_le_pow_right (show 0<2 by decide) h
    have := Nat.mul_le_mul_left (2^r) (show 1≤u by omega)
    omega
  omega

theorem arista {a b L : Nat} (l : a+1<2^L) (h : Baja a b) :
    Cita a b (L+2) (L+2) 2 1 := by
  rcases h with ⟨e,rfl⟩|⟨_,e,f⟩|⟨e,f⟩|⟨_,e,rfl,F,⟨r,u,t,o,rfl⟩,f⟩
  · refine ⟨1,0,by omega,by omega,by omega,by omega,?_⟩
    change T a=a/2
    unfold T; split <;> omega
  · refine ⟨2,0,by omega,by omega,by omega,by omega,?_⟩
    change T (T a)=b
    unfold T; split <;> split <;> omega
  · refine ⟨0,1,by omega,by omega,by omega,by omega,?_⟩
    change a=T b
    unfold T; split <;> omega
  have w := exponente l t o
  have y := Triangulo.racha _ _ _ t
  cases r with
  | zero => omega
  | succ r =>
    rw [Nat.pow_succ',Nat.mul_assoc] at t y f
    have v : a/2+1=2^r*u := by omega
    exact ⟨r+1+2,r+2,by omega,by omega,by omega,by omega,
      unir y (Triangulo.racha _ _ _ v) (by omega)⟩

theorem final {a b L : Nat} (l : a+1<2^L) (h : Ultima a b) :
    Cita a b (L+2) (L+2) 1 1 := by
  rcases h with rfl|⟨_,rfl⟩|⟨rfl,F,⟨r,u,t,o,rfl⟩,f⟩
  · exact ⟨0,0,by omega,by omega,by omega,by omega,rfl⟩
  · exact ⟨1,0,by omega,by omega,by omega,by omega,rfl⟩
  have w := exponente l t o
  have v : 2*a+1+1=2^(r+1)*u := by rw [Nat.pow_succ',Nat.mul_assoc]; omega
  have x := Triangulo.racha _ _ _ v
  rw [Nat.pow_succ',Nat.mul_assoc] at x
  exact ⟨r+2,r+1+2,by omega,by omega,by omega,by omega,
    (unir x (Triangulo.racha _ _ _ t) f).symm⟩

theorem cadena {a b c n L : Nat} (g : 0<a) (l : a+1<2^L) (p : Camino a n c)
    (h : Ultima c b) : Cita a b (L+2+2*n) (L+2+n) (2*n+1) (n+1) := by
  induction p with
  | fin => exact final l h
  | paso e _ ih =>
    obtain ⟨u,v,_⟩ := menor g e
    exact pegar (arista l e) (ih u (by omega) h)

theorem comun {x y z H L : Nat}
    (p : Huella H x z) (q : Huella H y z)
    (u : ∀ i, i≤H → 0<iterar i x ∧ iterar i x+1<2^L)
    (v : ∀ j, j≤H → 0<iterar j y ∧ iterar j y+1<2^L) :
    ∃ i j, i≤H+10*L+3 ∧ j≤H+10*L+3 ∧ iterar i x=iterar j y := by
  obtain ⟨i,r,n,a,t,f⟩ := p
  obtain ⟨j,s,m,b,w,e⟩ := q
  obtain ⟨g,l⟩ := u i r
  obtain ⟨h,o⟩ := v j s
  have := longitud g l t
  have := longitud h o w
  obtain ⟨c,d,_,_,_,_,A⟩ := cadena g l t f
  obtain ⟨a',b',_,_,_,_,B⟩ := cadena h o w e
  refine ⟨i+(c+(b'-d)),j+(a'+(d-b')),by omega,by omega,?_⟩
  rw [sumar i,sumar j,sumar c,sumar a',A,B,← sumar,← sumar,
    show d+(b'-d)=b'+(d-b') by omega]

#print axioms longitud
#print axioms pegar
#print axioms arista
#print axioms final
#print axioms cadena
#print axioms comun
end RelojVecinas
