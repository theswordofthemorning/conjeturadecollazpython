import CodexBPositiva
import SalidaBandas

/- Codex B. Se utiliza el factor 3 que dio la salida de dos bits.
   El peso del representante menor que B reemplaza la cota 2^(n+s)≤3^n. -/
namespace CodexBFrente
open Salidas Reinicios PrecioLibre CodexBPositiva
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2000000

def admisible (q s B : Nat) := 2^(q+s)≤3^q*B ∧ acota q s B

theorem corre {q s B n : Nat} (a : admisible q s B) (h : q≤n) :
    admisible n s B := by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le h
  rw [admisible,acota,Nat.add_right_comm q m s,Nat.pow_add 2,Nat.pow_add 3,
    Nat.mul_right_comm (3^q)]
  refine ⟨Nat.mul_le_mul a.1 (Nat.pow_le_pow_left (by decide : 2≤3) _),?_⟩
  intro y l i
  rw [IntervaloVisita.suma]
  exact Nat.add_le_add (a.2 y l i) (UltimoImpar.tope _ _)

theorem representante {E y n g v D : Nat}
    (r : D<3^g) (e : peso E y=n+g) (z : 0<n) (i : y%2=1)
    (h : iterar E y=3^(n+g)*v+D) :
    ∃ a, a%2=1 ∧ 3^n*a<2^E ∧ peso E a=n+g ∧ 0<g := by
  have b : 2^E*v≤y := by
    by_contra! k
    have f:=FranjaPalabras.estricta E y v k
    rw [e] at f
    omega
  let a:=y-2^E*v
  have eq : a+2^E*v=y := Nat.sub_add_cancel b
  obtain ⟨f,p⟩:=alzar E a v
  rw [eq,e] at p
  rw [eq,h,←p] at f
  have d : iterar E a=D := by omega
  have k:=UltimoImpar.tope E a
  have hi : a%2=1 := by
    obtain ⟨m,g0⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : E≠0)
    rw [g0,Nat.pow_succ',Nat.mul_assoc] at eq
    omega
  have j:=GiroMinimo.piso E a
  rw [←p,d,Nat.pow_add,Nat.mul_right_comm] at j
  have c:=Nat.lt_of_le_of_lt j
    (Nat.mul_lt_mul_of_pos_left r (Nat.pow_pos (by decide)))
  have t:=Nat.lt_of_mul_lt_mul_right c
  have g0 : 0<g := by
    by_contra! f0
    rw [show g=0 by omega,Nat.pow_zero] at r j
    rw [show D=0 by omega,Nat.mul_zero,Nat.mul_one] at j
    have q:=Nat.mul_pos (Nat.pow_pos (n:=n) (by decide : 0<3)) (show 0<a by omega)
    omega
  exact ⟨a,hi,t,p.symm,g0⟩

theorem impide {j w n g x D v u c s B : Nat}
    (a : 2^j≤3^w) (prec : 3^u<2^(u+c+1)) (pares : j+c≤w+s)
    (tabla : admisible (n+1) s B) (pos : 0<n) (r : D<3^g) :
    ¬pase (j+n) (w+n+g) u x (3^(n+g)*(3*v)+D) := by
  rintro ⟨d,y,h,b,t⟩
  by_cases p : peso d y≤n+g
  · exact FrentePositivo.primer_caso a pos r h p t
  obtain ⟨f,E,k,e,i⟩:=CodexBPase.tomar (show n+1+g≤peso d y by omega) (by omega)
  have l:=PrecioLibre.pares t b prec
  subst d
  rw [IntervaloVisita.suma,e] at l
  rw [sumar,←Nat.mul_assoc,←Nat.pow_succ,show (n+g).succ=n+1+g by omega] at h
  have u1:=UltimoImpar.tope f y
  have he : E≤n+1+s := by omega
  obtain ⟨m,a0,c0,p0,w0⟩:=representante r e (by omega) i h
  have x0:=Nat.lt_of_lt_of_le c0 (Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0<2) he) tabla.1)
  have t0:=tabla.2 m (Nat.lt_of_mul_lt_mul_left x0) a0
  obtain ⟨z,hz⟩:=Nat.exists_eq_add_of_le he
  rw [hz,IntervaloVisita.suma,p0] at t0
  omega

theorem tabla239 : admisible 239 153 9371 := by
  exact ⟨by decide +kernel,peso239⟩

theorem tabla224 (c : acota 224 153 4103433) : admisible 224 153 4103433 := by
  exact ⟨by decide +kernel,c⟩

theorem tropiezo : ¬admisible 223 153 6155149 := by
  intro h
  have l:=h.2 5649499 (by decide) (by decide)
  rw [show peso (223+153) 5649499=227 by decide +kernel] at l
  omega

#print axioms corre
#print axioms representante
#print axioms impide
#print axioms tabla239
#print axioms tabla224
#print axioms tropiezo
end CodexBFrente
