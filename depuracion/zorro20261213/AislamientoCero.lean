/- Si cada hoja del origen derecho es al menos su hijo R, el origen
   queda aislado a fecha cero entre los lados de índice no mayor. -/
import AtajoDerecho
namespace AislamientoCero
open Salidas RaicesGrafo VecinasPrefijo TerminalesHuella FechasTerminales
open EntrarBloques InduccionImpares RedHuellas BloquesCodigo PrimerCodigo

def Grande (p : Nat) := ∀ t, Hoja (81*p+20) t → 54*p+13≤t

variable {p b c t a v r k : Nat}

theorem alto (d : Datos p r v (8^k*a)) (g : 0<a) (h : 0<r+3*k) : Grande p := by
  intro s z
  have q : Hoja (iterar 0 (origen (2*p+1))) s := by
    rw [origenDerecho,show 9*(9*p+2)+2=81*p+20 by omega]
    exact z
  by_cases o : 0<r
  · have := antes d o q
    omega
  have l := entrada d
  rw [show r=0 by omega,origenDerecho,show 9*(9*p+2)+2=81*p+20 by omega] at l
  change 81*p+20=nodo _ at l
  rw [l] at z
  have := (recorrer g (rangos d).2.1 (inicial d)).2 0 s (by omega) z
  omega

theorem cuarta (w : Baja b c) : 4*c≤3*b+1 := by unfold Baja at w; omega

theorem vivo (o : b%9=2) : ¬Terminal b := by
  intro l
  exact l ((2*b-1)/3) (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))

theorem unicoPaso (o : b%9=2) (e : b≤81*p+20) (g : 54*p+13≤t)
    (h : Hoja b t) : (b=81*p+20 ∧ t=54*p+13) ∨ 4*t=3*b+1 := by
  obtain ⟨⟨j,w⟩,z⟩ := h
  cases w with
  | fin => exact False.elim (vivo o z)
  | paso u v =>
    have := cuarta u
    cases v with
    | fin => rcases u with w|w|w|⟨_,_,y,_⟩ <;> omega
    | paso r y =>
      have l := cuarta r
      have m := VecinasPrefijo.menor (by omega) u
      have n := VecinasPrefijo.menor m.1 r
      have := RelojFuente.limite n.1 (show Ruta _ t from ⟨_,y⟩)
      omega

theorem unicoOrigen (u : Grande p) (o : b%9=2) (e : b≤81*p+20)
    (w : Hoja (81*p+20) t) (h : Hoja b t) : b=81*p+20 := by
  have := unicoPaso o e (u _ w) h
  have := unicoPaso (by omega) (Nat.le_refl _) (u _ w) w
  omega

def Dentro (p a : Nat) := a=81*p+20 ∨ Hoja (81*p+20) a

theorem conservar (u : Grande p) (d : Red (p+1) 0 a b) : Dentro p a ↔ Dentro p b := by
  induction d with
  | @hoja l x s g w h =>
    obtain ⟨i,f,h⟩ := h
    rw [show i=0 by omega] at h
    change Hoja x s at h
    unfold Lado at w
    have o : x%9=2 := by omega
    constructor
    · rintro (rfl|k)
      · exact Or.inr h
      exact False.elim (vivo o k.2)
    rintro (rfl|k)
    · exact False.elim (vivo (by omega) h.2)
    exact Or.inl (unicoOrigen u o (by omega) k h)
  | vuelta _ ih => exact ih.symm
  | unir _ _ i j => exact i.trans j

theorem aislado (u : Grande p) : ¬Menor (2*p+1) (p+1) 0 := by
  rintro ⟨w,f,_,d⟩
  rw [origenDerecho,show 9*(9*p+2)+2=81*p+20 by omega] at d
  have := (conservar u d).mp (Or.inl rfl)
  have h : origen w%9=2 ∧ origen w<81*p+20 := by unfold origen; split <;> omega
  rcases this with b|b
  · omega
  exact vivo h.1 b.2

theorem exacto (u : Grande p) (e : p%27=12) (H : Nat) :
    Menor (2*p+1) (p+1) H ↔ 1≤H := by
  constructor
  · intro d
    cases H with
    | zero => exact False.elim (aislado u d)
    | succ => omega
  exact AtajoDerecho.doce e (by omega)

end AislamientoCero
#print axioms AislamientoCero.alto
#print axioms AislamientoCero.unicoOrigen
#print axioms AislamientoCero.aislado
#print axioms AislamientoCero.exacto
