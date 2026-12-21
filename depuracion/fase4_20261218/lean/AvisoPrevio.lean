import VueltaVecina

/- Un aviso de salida 00 puede haberse creado antes de la entrada 16.
   Se incluye el criterio de elevación con relojes distintos. -/
namespace AvisoPrevio
open Salidas Reinicios

theorem izquierda {j s x u z y k : Nat}
    (hz : iterar j x = z) (hr : z+1=2^(s+1)*u)
    (fin : iterar (s+1) z % 4 = 0) (hy : iterar k y = z/2) :
    iterar (j+(s+1+2)) x = iterar (k+(s+2)) y := by
  rw [sumar,hz,sumar (s+1) 2,sumar k (s+2),hy,sumar s 2]
  apply VueltaVecina.dos fin
  have a := repetir vuelta1 (s+1) z u hr
  rw [Nat.one_mul,Nat.pow_succ',Nat.mul_assoc] at a
  rw [Nat.pow_succ',Nat.mul_assoc] at hr
  have b := repetir vuelta1 s (z/2) u (by omega)
  rw [Nat.one_mul] at b
  omega

def aviso (x j : Nat) : Prop :=
  let z := iterar j x
  let c := 3^peso j x * 2^(16-j)
  (1<z ∧ z<2*x+1 ∧ c≤2*65536) ∨
    (2<z ∧ z%3=2 ∧ z<3*x+2 ∧ c%3=0 ∧ c≤3*65536)

theorem vigente {x j : Nat} (hj : j≤16) (h : aviso x j) (q : Nat)
    (paridad : iterar j (x+65536*q) % 2 = 1) :
    ∃ y k, 0<y ∧ y<x+65536*q ∧ k≤1 ∧ iterar k y = iterar j (x+65536*q)/2 := by
  have escala : 65536*q=2^j*(2^(16-j)*q) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le hj]
  have e : iterar j (x+65536*q) = iterar j x+(3^peso j x*2^(16-j))*q := by
    rw [escala,(alzar j _ _).1,Nat.mul_assoc]
  dsimp only [aviso] at h
  rw [e] at paridad
  rw [e]
  rcases h with ⟨a,b,c⟩|⟨a,b,c,d,l⟩
  · have m:=Nat.mul_le_mul_right q c
    exact ⟨_,0,by omega,by omega,by decide,rfl⟩
  · have m:=Nat.mul_le_mul_right q l
    have g : ((3^peso j x*2^(16-j))*q)%3=0 := by rw [Nat.mul_mod,d]; omega
    refine ⟨(iterar j x+(3^peso j x*2^(16-j))*q-2)/3,1,by omega,by omega,by decide,?_⟩
    rw [abrir,iterar]
    unfold T
    split <;> omega

theorem cubre {x j s u : Nat} (hj : j≤16) (h : aviso x j) (q : Nat)
    (hr : iterar j (x+65536*q)+1=2^(s+1)*u)
    (fin : iterar (s+1) (iterar j (x+65536*q)) % 4 = 0) :
    ∃ y d, 0<y ∧ y<x+65536*q ∧ d≤s+3 ∧
      iterar (j+(s+1+2)) (x+65536*q) = iterar d y := by
  have p : iterar j (x+65536*q) % 2 = 1 := by
    rw [Nat.pow_succ',Nat.mul_assoc] at hr
    omega
  obtain ⟨y,k,a,b,c,e⟩:=vigente hj h q p
  exact ⟨y,k+(s+2),a,b,by omega,izquierda rfl hr fin e⟩

/- La pendiente se compara en enteros. No se exige igualdad de pesos. -/
theorem levantar {j d x y a b : Nat} (hy : 0<y) (menor : y<x)
    (cita : iterar j x = iterar d y)
    (igual : 3^peso j x*a = 3^peso d y*b) (pend : 2^d*b ≤ 2^j*a)
    (q : Nat) : 0 < y+2^d*b*q ∧ y+2^d*b*q < x+2^j*a*q ∧
      iterar j (x+2^j*a*q) = iterar d (y+2^d*b*q) := by
  have h := Nat.mul_le_mul_right q pend
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.mul_assoc (2^j),Nat.mul_assoc (2^d),(alzar j _ _).1,(alzar d _ _).1,
      ←Nat.mul_assoc (3^peso j x),←Nat.mul_assoc (3^peso d y),igual,cita]

def vale (f : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (j,d,x,y,a,b):=f
  decide (0<y ∧ y<x ∧ iterar j x = iterar d y ∧
    3^peso j x*a = 3^peso d y*b ∧ 2^d*b ≤ 2^j*a)

theorem familia {j d x y a b : Nat} (h : vale (j,d,x,y,a,b) = true) :
    ∀ q, 0 < y+2^d*b*q ∧ y+2^d*b*q < x+2^j*a*q ∧
      iterar j (x+2^j*a*q) = iterar d (y+2^d*b*q) := by
  simp only [vale,decide_eq_true_eq] at h
  obtain ⟨i,m,c,g,p⟩:=h
  exact levantar i m c g p

#print axioms izquierda
#print axioms cubre
#print axioms familia
end AvisoPrevio
