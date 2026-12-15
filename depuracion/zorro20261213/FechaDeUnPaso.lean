/- Fecha exacta a la que una prolongación firme puede recibir un visitante de reloj uno. -/
import VisitaEnUnPaso
namespace RamaImpar.VisitaUno
open Salidas Reinicios AlturaVecinas
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

def Posible (r h d : Nat) : Prop :=
  ∃ i, UnPaso (r+9*2^h*i) (h+d) ∧ Adelanto (r+9*2^h*i) (h+d)

def Regla (r h d : Nat) : Prop :=
  ∃ v, 2^(h+d)≤3^(peso h r+v) ∧ 2*3^(peso h r+v)<3*2^(h+d) ∧
    ((v=0 ∧ iterar h r%3=2^(d+1)%3) ∨ (0<v ∧ v+2≤d))

theorem porImpar {m n x : Nat} (b : m<n) (u : n≤x) (f : iterar 1 m=x) :
    x%3=2 ∧ 2*x<3*n := by
  have g : T m=x := f
  rcases marcha m with ⟨_,_⟩|⟨_,_⟩ <;> omega

theorem final {n h : Nat} (a : UnPaso n h) (b : Firme n h) :
    iterar h n%3=2 ∧ 2*iterar h n<3*n := by
  obtain ⟨m,B,u⟩ := a
  have v := (u 0).2
  have w := b 0 h (Nat.le_refl _)
  simp only [Nat.mul_zero,Nat.add_zero] at v w
  exact porImpar v.1 w v.2

theorem pesoBajo {n h : Nat} (l : 2≤h) (a : UnPaso n h) (b : Firme n h) :
    2*3^peso h n<3*2^h := by
  obtain ⟨m,B,f⟩ := a
  have u := porImpar (f (n+1)).2.1 (b _ h (Nat.le_refl _)) (f (n+1)).2.2
  rw [(alzarNueve h n _).1,Nat.pow_add,Nat.mul_right_comm (3^peso h n),Nat.mul_assoc 9] at u
  have q : 2*3^peso h n≤3*2^h := by
    by_cases t : 2*3^peso h n≤3*2^h
    · exact t
    have v := Nat.mul_le_mul_right (n+1) (show 3*2^h+1≤2*3^peso h n by omega)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 3,Nat.mul_assoc 2] at v
    omega
  have p := imparTres (peso h n)
  obtain ⟨i,v⟩ := Nat.exists_eq_add_of_le l
  have z : 2^h=4*2^i := by rw [v,Nat.pow_add]
  omega

theorem ultimoPar {n h : Nat} (a : UnPaso n (h+1)) (b : Firme n (h+1)) :
    iterar h n%2=0 ∧ 2*iterar (h+1) n=iterar h n := by
  have t := (final a b).2
  have u := b 0 h (by omega)
  simp only [Nat.mul_zero,Nat.add_zero] at u
  rw [(ultimo h n).1] at t ⊢
  rcases marcha (iterar h n) with ⟨_,_⟩|⟨_,_⟩ <;> omega

theorem parAnterior {n h : Nat} (a : UnPaso n (h+2)) (b : Firme n (h+2)) :
    iterar h n%2=0 := by
  have t := (final a b).1
  have u := (ultimoPar a b).2
  change 2*iterar (h+2) n=iterar (h+1) n at u
  rw [(ultimo h n).1] at u
  rcases marcha (iterar h n) with ⟨_,_⟩|⟨_,_⟩ <;> omega

theorem sinImpares {d x : Nat} (a : peso d x=0) : 2^d*iterar d x=x := by
  induction d generalizing x with
  | zero => simp [iterar]
  | succ d ih =>
    rw [peso] at a
    rw [iterar,Nat.pow_succ',Nat.mul_assoc,ih (x:=T x) (by omega)]
    rcases marcha x with ⟨_,_⟩|⟨_,_⟩ <;> omega

theorem restoDoble (d x : Nat) : (2^d*x)%3=2^(d+1)%3 ↔ x%3=2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ' (m:=2) (n:=d),Nat.mul_assoc,Nat.pow_succ 2 (d+1)]
    omega

theorem restoOrigen (h r i : Nat) :
    iterar h (r+9*2^h*i)%3=iterar h r%3 := by
  rw [(alzarNueve _ _ _).1,Nat.pow_add,Nat.mul_right_comm (3^peso h r)]
  omega

theorem limitePeso {n h d : Nat} (a : UnPaso n (h+d)) (b : Firme n (h+d))
    (p : 0<peso d (iterar h n)) : peso d (iterar h n)+2≤d := by
  cases d with
  | zero => simp [peso] at p
  | succ d =>
    cases d with
    | zero =>
      have u := (ultimoPar a b).1
      simp [peso,u] at p
    | succ d =>
      have u := (ultimoPar a b).1
      have t := parAnterior a b
      change iterar (h+d+1) n%2=0 at u
      change iterar (h+d) n%2=0 at t
      have l := cantidad d (iterar h n)
      have f := sumaPesos h (d+2) n
      rw [←Nat.add_assoc,(ultimo _ _).2,u,Nat.add_zero,
          (ultimo _ _).2,t,Nat.add_zero,sumaPesos] at f
      change peso (d+2) (iterar h n)+2≤d+2
      omega

theorem firmeDeAdelanto {n h : Nat} (e : Adelanto n h) : Firme n h := by
  obtain ⟨i,b,u⟩ := e 0
  have p : i=0 := by simp at b; omega
  intro t
  simpa only [p,Nat.pow_zero,Nat.one_mul,Nat.zero_add,Nat.add_zero] using (u t).2

theorem necesario {r h d : Nat} (l : 2≤h+d) (a : Posible r h d) : Regla r h d := by
  obtain ⟨i,u,t⟩ := a
  let n := r+9*2^h*i
  have f : Firme n (h+d) := firmeDeAdelanto t
  have m := pesaFirme f
  have b := pesoBajo l u f
  have w : peso (h+d) n=peso h r+peso d (iterar h n) := by
    rw [sumaPesos]
    exact congrArg (·+peso d (iterar h n)) (alzarNueve _ _ _).2
  change 2*3^peso (h+d) n<3*2^(h+d) at b
  rw [w] at m b
  refine ⟨_,m,b,?_⟩
  by_cases z : peso d (iterar h n)=0
  · left
    refine ⟨z,?_⟩
    have v := (final u f).1
    rw [Salidas.sumar] at v
    have q := (restoDoble d _).mpr v
    change (2^d*iterar d (iterar h n))%3=2^(d+1)%3 at q
    rwa [sinImpares z,restoOrigen] at q
  · right
    exact ⟨by omega,limitePeso u f (by exact Nat.pos_of_ne_zero z)⟩

theorem soloPares {r h d : Nat} (p : 0<r) (e : Firme r h)
    (a : 2^(h+d)≤3^peso h r) (b : 2*3^peso h r<3*2^(h+d))
    (c : iterar h r%3=2^(d+1)%3) : Posible r h d := by
  obtain ⟨i,_,f,w⟩ := alzarPares e a
  let n := r+9*2^h*i
  have z : peso d (iterar h n)=0 := by
    rw [sumaPesos,(alzarNueve _ _ _).2] at w
    unfold n
    omega
  have y : iterar (h+d) n%3=2 := by
    rw [Salidas.sumar,←restoDoble d,sinImpares z]
    exact (restoOrigen _ _ _).trans c
  obtain ⟨j,t,v⟩ := desde (show 0<n by unfold n; omega) f y (by rw [w]; exact b)
  refine ⟨i+2^d*j,?_⟩
  rw [Nat.mul_add,←Nat.add_assoc,←desplazarOrigen]
  exact ⟨t,v⟩

-- Se leen s impares, j pares, un impar y los dos pares finales.
theorem conImpares {r h s j : Nat} (p : 0<r) (e : Firme r h)
    (a : 2^(h+s+j+1+2)≤3^(peso h r+s+1))
    (b : 2*3^(peso h r+s+1)<3*2^(h+s+j+1+2)) :
    Posible r h (s+j+1+2) := by
  obtain ⟨i,q,_,v⟩ := tomarRacha r h s
  let n := r+9*2^h*i
  have f : Firme n (h+s) := by
    simpa only [Nat.mul_zero,Nat.add_zero] using alargarFirme e (l:=0) (by omega) v 0
  have w : peso (h+s) n=peso h r+s := by
    rw [sumaPesos,pesoUnos (show 2^s∣iterar h n+1 from ⟨q,v⟩)]
    exact congrArg (·+s) (alzarNueve h r i).2
  have l : 2^(h+s+j)≤3^peso (h+s) n := by
    rw [w]
    rw [Nat.pow_add 2 _ 2,Nat.pow_succ 2 (h+s+j),Nat.pow_succ 3 (peso h r+s)] at a
    omega
  obtain ⟨u,_,f2,w2⟩ := alzarPares f l
  rw [←w,←w2] at a b
  obtain ⟨t,t1,t2⟩ := lectura (by unfold n; omega) f2 (by decide : 0<1) a b
  refine ⟨i+2^s*(u+2^j*t),?_⟩
  rw [show h+(s+j+1+2)=h+s+j+1+2 by omega,Nat.mul_add (9*2^h),←Nat.add_assoc r,
      ←desplazarOrigen,Nat.mul_add (9*2^(h+s)),←Nat.add_assoc,←desplazarOrigen]
  exact ⟨t1,t2⟩

theorem fecha {r h d : Nat} (p : 0<r) (e : Firme r h) (l : 2≤h+d) :
    Posible r h d ↔ Regla r h d := by
  refine ⟨necesario l,?_⟩
  rintro ⟨v,a,b,⟨z,c⟩|⟨u,y⟩⟩
  · rw [z,Nat.add_zero] at a b
    exact soloPares p e a b c
  · obtain ⟨s,w⟩ := Nat.exists_eq_add_of_le u
    let j := d-v-2
    have q : d=s+j+1+2 := by unfold j; omega
    rw [show peso h r+v=peso h r+s+1 by omega,show h+d=h+s+j+1+2 by omega] at a b
    rw [q]
    exact conImpares p e a b

#print axioms final
#print axioms parAnterior
#print axioms necesario
#print axioms soloPares
#print axioms conImpares
#print axioms fecha
end RamaImpar.VisitaUno
