import RamaPar

/- La condición de dos salidas se verifica en una fecha local.
   También vale al observar sólo una parte de la racha inicial. -/
namespace HuellaPar
open Salidas Reinicios RelojPar QuinceMenos
variable {s i j b x X y a u z v g l q : ℕ}

theorem aplaza (h : cita b X i) (d : i≤s) : cita b X s := by
  obtain ⟨y,D,hp,hm,c⟩ := h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le d
  exact ⟨y,D+k,hp,hm,by rw [sumar D k,sumar i k,c]⟩

theorem dos_salidas (eq : iterar j x=X) (p : X+1=2^(s+1)*u) (h : u%2=1)
    (e : cita x ((X-1)/2) 0) (d : cita x (3*X+2) 0) :
    cita x x (j+(s+1+2)) := by
  obtain ⟨y,D,hp,hm,c⟩ := d
  rw [iterar] at c
  rcases resuelve p h c with r|r
  · obtain ⟨z,l,a,t,w⟩ := e
    have k : (X-1)%2=0 := by rw [pow_succ',mul_assoc] at p;omega
    rw [iterar,←show T (X-1)=(X-1)/2 by rw [T,ite_eq_left k]] at w
    refine ⟨z,l+(s+1+1),a,t,?_⟩
    rw [sumar l (s+1+1),sumar j (s+1+2),eq,r.2,w]
    rfl
  · exact ⟨y,D+(s+1+2),hp,hm,by rw [sumar j (s+1+2),eq,r.2]⟩

theorem lado (h : 1<x) (p : x+1=2^s*u) (r : u%2=1)
    (t : 2≤s) (d : i≤s) (a : cita x x i ∨ cita x (3*x+2) i) :
    cita x x (s+2) := by
  rcases a with v|v
  · exact aplaza v (by omega)
  by_cases c : iterar s x%4=2
  · exact (rama t p r c le_rfl).mpr (.inr (aplaza v d))
  have q := (nudo t p r).1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤s by omega)
  rw [Nat.add_comm 1 k] at p q c ⊢
  obtain ⟨l,m⟩ := vecinos p
  have w := (dos_saltos l m q).1 (by omega)
  exact ⟨x-1,k+1+2,by omega,by omega,by rw [sumar (k+1) 2,sumar (k+1) 2,w]⟩

def pasoColumna (i b g l z : ℕ) : ℕ := 2^l*3^(i+g+2+b-peso l z)
def objetivo (g x : ℕ) := 3^g*(x+1)-1

theorem objetivo_eq (g x : ℕ) : objetivo g x+1=3^g*(x+1) := by
  have t : 0<3^g*(x+1) := by positivity
  unfold objetivo;omega

theorem certificado (h : x+1=2^i*v) (hp : 0<z) (hz : z<x)
    (e : iterar l z=iterar i (objetivo g x))
    (m : peso l z≤ i+g+2+b) (t : pasoColumna i b g l z ≤ 2^i*3^(2+b)) (q : ℕ) :
    let X := x+2^i*3^(2+b)*q
    cita X (objetivo g X) i := by
  intro X
  refine ⟨z+pasoColumna i b g l z*q,l,by omega,
    Nat.add_lt_add_of_lt_of_le hz (Nat.mul_le_mul_right _ t),?_⟩
  have f : objetivo g x+1=2^i*(3^g*v) := by
    rw [objetivo_eq,h,mul_left_comm]
  have d : objetivo g X+1=2^i*(3^g*(v+3^(2+b)*q)) := by
    rw [objetivo_eq,show X+1=x+1+2^i*3^(2+b)*q by unfold X;omega,h]
    ring
  apply Nat.add_right_cancel (m:=1)
  rw [pasoColumna,mul_assoc (2^l),(alzar l z _).1,e,
      ←mul_assoc (3^peso l z),←pow_add,Nat.add_sub_of_le m,
      ImparesSocio.racha d,add_right_comm _ _ 1,ImparesSocio.racha f]
  simp only [pow_add]
  ring

theorem por_columna (hx : 1<x) (h : x+1=2^i*v) (hp : 0<z) (hz : z<x)
    (hg : g≤1) (e : iterar l z=iterar i (objetivo g x))
    (m : peso l z≤ i+g+2+b) (t : pasoColumna i b g l z ≤ 2^i*3^(2+b))
    (hs : 2≤ i) (d : i≤s) (p : x+2^i*3^(2+b)*q+1=2^s*u) (r : u%2=1) :
    cita (x+2^i*3^(2+b)*q) (x+2^i*3^(2+b)*q) (s+2) := by
  apply lado (by omega) p r (hs.trans d) d
  have a := certificado h hp hz e m t q
  have f (X : ℕ) : objetivo 1 X=3*X+2 := by simp only [objetivo,pow_one];omega
  rcases (show g=0 ∨ g=1 by omega) with e'|e' <;> subst g
  · left;simpa [objetivo] using a
  · right;simpa only [f] using a

#print axioms dos_salidas
#print axioms lado
#print axioms certificado
#print axioms por_columna
end HuellaPar
