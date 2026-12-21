import VueltaVecina

/- Segundo control del autómata del vecino de Codex B.
   Se usa el reloj común. La prueba vale para cualquier número de
   filas, con descarte libre de transiciones en el estado cero. -/
namespace PesoVecino
open Salidas Reinicios

structure Estado where
  a : Int
  b : Int
  c : Int
  par : Nat
  impar : Nat

def relacion (f : Estado) (x y : Nat) : Prop := f.b*y=f.a*x+f.c
def proximo (f : Estado) (i : Nat) := if i=0 then f.par else f.impar

def reglas (f g : Estado) (i : Nat) : Prop :=
  let t := ((i:Int)+f.c)%2
  f.b%2=1 ∧ f.a%2=1 ∧
    (1+2*t)*g.b*f.a=(1+2*(i:Int))*g.a*f.b ∧
    g.b*((1+2*t)*f.c+f.b*t)=f.b*(g.a*i+2*g.c)

instance (f g : Estado) (i : Nat) : Decidable (reglas f g i) := by
  unfold reglas
  exact inferInstance

theorem identidad {X Y x y a b c p q d s t i k : Int}
    (f : b*y=a*x+c) (o : b%2=1)
    (e : 2*X=s*x+i) (h : 2*Y=t*y+k)
    (l : t*q*a=s*p*b) (r : q*(t*c+b*k)=b*(p*i+2*d)) :
    q*Y=p*X+d := by
  have j : b*(q*Y)=b*(p*X+d) := by grind
  exact Int.eq_of_mul_eq_mul_left (by omega : b≠0) j

theorem paso (x : Nat) :
    2*(T x:Int)=(1+2*(x%2:Nat))*x+(x%2:Nat) := by
  unfold T
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h] <;> omega

theorem conectar {x y : Nat} {f g : Estado} (r : relacion f x y)
    (h : reglas f g (x%2)) : relacion g (T x) (T y) := by
  obtain ⟨p,q,l,k⟩:=h
  have m : ((x%2:Nat)+f.c)%2=(y%2:Nat) := by
    have v:=congrArg (fun z : Int => z%2) r
    change f.b*(y:Int)%2 = (f.a*x+f.c)%2 at v
    rw [Int.add_emod,Int.mul_emod,Int.mul_emod f.a,p,q] at v
    omega
  rw [m] at l k
  exact identidad r p (paso x) (paso y) l k


abbrev Tabla := Array Estado
def fila (v : Tabla) (s : Nat) := v[s]?.getD ⟨1,1,0,0,0⟩

def valida (v : Tabla) (s i : Nat) : Bool :=
  let f:=fila v s
  let n:=proximo f i
  decide (n=0) || (decide (n<v.size) && decide (reglas f (fila v n) i))

def correcta (v : Tabla) : Bool :=
  decide (2<v.size) && decide ((fila v 0).par=0) && decide ((fila v 0).impar=0) &&
  decide ((fila v 1).a=1) && decide ((fila v 1).b=1) && decide ((fila v 1).c=0) &&
  decide ((fila v 2).a=1) && decide ((fila v 2).b=3) && decide ((fila v 2).c=(-2)) &&
  (List.range v.size).all fun i=>valida v i 0 && valida v i 1

def leer (v : Tabla) : Nat → Nat → Nat → Nat
  | 0,s,_ => s
  | n+1,s,x => leer v n (proximo (fila v s) (x%2)) (T x)

theorem llega {v : Tabla} (h : correcta v=true) {n s x y : Nat} (u : s<v.size)
    (r : s=0 ∨ relacion (fila v s) x y) (l : leer v n s x=1) :
    iterar n x=iterar n y := by
  simp only [correcta,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,z⟩,zz⟩,a⟩,b⟩,c⟩,_⟩,_⟩,_⟩,t⟩:=h
  induction n generalizing s x y with
  | zero =>
    rw [leer] at l
    subst s
    have e:=r.resolve_left (by decide)
    simp only [relacion,a,b,c,Int.one_mul,Int.add_zero] at e
    change x=y
    omega
  | succ n ih =>
    have p:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp t s (List.mem_range.mpr u))
    have k : valida v s (x%2)=true := by
      rcases Nat.mod_two_eq_zero_or_one x with e|e
      · rw [e]; exact p.1
      rw [e]; exact p.2
    simp only [valida,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at k
    rw [leer] at l
    refine ih (y:=T y) ?_ ?_ l
    · rcases k with e|e
      · omega
      exact e.1
    rcases k with e|e
    · exact Or.inl e
    rcases r with g|g
    · left
      subst s
      simp [proximo,z,zz]
    exact Or.inr (conectar g e.2)

theorem fija (v : Tabla) (n s z q : Nat) :
    leer v n s (z+2^n*q)=leer v n s z := by
  induction n generalizing s z q with
  | zero => rfl
  | succ n ih => rw [leer,leer,(bit z n q).1,(bit z n q).2,ih]

theorem vecino {v : Tabla} {x u k n : Nat} (h : correcta v=true)
    (f : x+1=2^(k+1)*u) (l : leer v n 2 (iterar (k+1) x)=1) :
    iterar (k+1+n) x=iterar (k+1+n) (x-1) := by
  have g:=h
  simp only [correcta,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨r,_⟩,_⟩,_⟩,_⟩,_⟩,a⟩,b⟩,c⟩,_⟩:=g
  rw [sumar,sumar (k+1) n (x-1)]
  refine llega h r (Or.inr ?_) l
  have w:=VueltaVecina.escalon f (show 1≤k+1 by omega)
  rw [show x+1-2^1=x-1 by omega,Nat.add_sub_cancel] at w
  have p:=repetir vuelta1 (k+1) x u f
  rw [Nat.one_mul,@Nat.pow_succ' 3 k,Nat.mul_assoc] at p
  simp only [relacion,a,b,c]
  omega

theorem eleva {v : Tabla} {x u k n : Nat} (h : correcta v=true) (a : 1<x)
    (f : x+1=2^(k+1)*u) (l : leer v n 2 (iterar (k+1) x)=1) (q : Nat) :
    let y:=x+2^(k+1+n)*q
    0<y-1 ∧ y-1<y ∧ iterar (k+1+n) y=iterar (k+1+n) (y-1) := by
  dsimp only
  refine ⟨by omega,by omega,vecino (u:=u+2^n*q) h ?_ ?_⟩
  · rw [Nat.pow_add,Nat.mul_assoc,Nat.add_right_comm x,f,Nat.mul_add]
  rw [Nat.pow_add,Nat.mul_assoc,(alzar _ _ _).1,Nat.mul_left_comm (3^_),fija]
  exact l

#print axioms conectar
#print axioms llega
#print axioms eleva
end PesoVecino
