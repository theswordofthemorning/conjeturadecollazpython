import CodexBSeparacionImpar

/- Codex B · Forma reducida de la progresión x + 2^d a n, a impar.
   Se escribe (T^d x,3^(peso d x) a). La igualdad decide exactamente
   si se pueden reunir dos progresiones con un plazo finito común,
   aun dejando elegir ambas fechas por separado en cada parámetro. -/
namespace CodexBFormaReducida
open Salidas Reinicios CodexBPendientesImpares CodexBSeparacionImpar Filter
variable {x y a b d e D i j : ℕ}

def Acotada (x u y v : ℕ) := ∃ D, ∀ n, Cita D (x+u*n) (y+v*n)
def Densa (x u y v : ℕ) := ∃ D, ∀ r k, 0<k →
  ∃ n, Cita D (x+u*(r+k*n)) (y+v*(r+k*n))

theorem baja (x a d n : ℕ) :
    iterar d (x+2^d*a*n)=(forma d x a).1+(forma d x a).2*n := by
  rw [mul_assoc,(alzar _ _ _).1,←mul_assoc (3^_)];rfl

theorem alinea (h : forma d x a=forma e y b) (n : ℕ) :
    iterar d (x+2^d*a*n)=iterar e (y+2^e*b*n) := by
  rw [baja,baja,h]

theorem continua (h : Cita D x y) (d e : ℕ) :
    Cita (D+max d e) (iterar d x) (iterar e y) := by
  obtain ⟨i,p,j,q,t⟩ := h
  refine ⟨i+e,by omega,j+d,by omega,?_⟩
  rw [←sumar,←sumar,show d+(i+e)=i+(d+e) by omega,
    show e+(j+d)=j+(d+e) by omega,sumar i (d+e),sumar j (d+e),t]

theorem separacion (p : Odd a) (q : Odd b)
    (g : forma d x a≠forma e y b) (D : ℕ) :
    ∃ r, r<2^(D+max d e) ∧ ∀ᶠ n:ℕ in atTop,
      ¬Cita D (x+2^d*a*(r+2^(D+max d e)*n)) (y+2^e*b*(r+2^(D+max d e)*n)) := by
  have u : Odd (3:ℕ) := by decide
  obtain ⟨r,l,h⟩ := separa (x:=(forma d x a).1) (y:=(forma e y b).1)
    (a:=(forma d x a).2) (b:=(forma e y b).2)
    (u.pow.mul p) (u.pow.mul q) (fun v=>g (Prod.ext v.1 v.2)) (D+max d e)
  refine ⟨r,l,h.mono (fun n f t=>f ?_)⟩
  have v := continua t d e
  rwa [baja,baja] at v

theorem reduce (p : Odd a) (q : Odd b) :
    Densa x (2^d*a) y (2^e*b) ↔ forma d x a=forma e y b := by
  constructor
  · rintro ⟨D,f⟩
    by_contra g
    obtain ⟨r,_,u⟩ := separacion p q g D
    obtain ⟨N,h⟩ := eventually_atTop.mp u
    obtain ⟨n,l⟩ := f (r+2^(D+max d e)*N) (2^(D+max d e)) (Nat.two_pow_pos _)
    apply h (N+n) (Nat.le_add_right _ _)
    rwa [mul_add (2^(D+max d e)),←add_assoc]
  intro g
  exact ⟨max d e,fun r k _=>⟨0,d,by omega,e,by omega,alinea g _⟩⟩

theorem exacta (p : Odd a) (q : Odd b) :
    Acotada x (2^d*a) y (2^e*b) ↔ forma d x a=forma e y b := by
  refine ⟨?_,fun g=>⟨max d e,fun n=>⟨d,by omega,e,by omega,alinea g n⟩⟩⟩
  rintro ⟨D,t⟩
  exact (reduce p q).mp ⟨D,fun r k _=>⟨0,t _⟩⟩

theorem mismo_paso (p : Odd a) :
    Acotada x (2^d*a) y (2^d*a) ↔ CodexBMismoPaso.Igual d x y := by
  rw [exacta p p,forma,forma,Prod.mk.injEq,CodexBMismoPaso.Igual]
  have v := Nat.odd_iff.mp p
  exact and_congr Iff.rfl ⟨fun t=>Nat.pow_right_injective (by decide : 2≤3)
    (Nat.mul_right_cancel (by omega : 0<a) t),fun t=>by rw [t]⟩

end CodexBFormaReducida
#print axioms CodexBFormaReducida.baja
#print axioms CodexBFormaReducida.alinea
#print axioms CodexBFormaReducida.separacion
#print axioms CodexBFormaReducida.reduce
#print axioms CodexBFormaReducida.exacta
#print axioms CodexBFormaReducida.mismo_paso
