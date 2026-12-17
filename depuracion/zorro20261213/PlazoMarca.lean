/- La primera marca exterior, si existe, se detecta en un plazo
   sublineal en M. Sin ella hay repetición dentro del mismo plazo. -/
import LongitudAcotada
import PicoOrdinario
namespace PlazoMarca
open Salidas VecinasPrefijo TerminalesHuella PrimeraMarca ConexionMarca PicoOrdinario
open LongitudAcotada TiempoTecho

def escala (M k : Nat) := 9*(M+1)≤2*2^(8*k)
def plazo (k : Nat) := limite k+8*k

variable {x y M k i j n L : Nat}

theorem rachaGeneral {H : Nat} (g : y<2^H) (o : y%2=1) :
    ∃ r, r≤H ∧ iterar r y%2=0 ∧ T y≤iterar r y := by
  obtain ⟨F,⟨r,t,e,v,b⟩,w⟩ := existe y
  have a := Triangulo.racha _ _ _ e
  have u : 2^r≤2^H := Nat.le_trans (Nat.le_of_dvd (by omega : 0<y+1) ⟨t,e⟩) (by omega)
  have d : r≤H := by
    apply Nat.le_of_not_lt
    intro h
    have p := Nat.pow_le_pow_right (by decide : 0<2) (show H+1≤r by omega)
    rw [Nat.pow_succ] at p
    have := Nat.pow_pos (n:=H) (by decide : 0<2)
    omega
  refine ⟨r,d,by omega,?_⟩
  cases r with
  | zero => omega
  | succ r =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e a
    have := Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by decide : 2≤3) r)
    unfold T
    split <;> omega

theorem localGeneral {H : Nat} (b : x≤M) (c : 9*(M+1)≤2*2^H)
    (p : ∀ j, j≤L+H → Limpio M (iterar j x)) :
    ∀ i, i≤L → iterar i x<2^H := by
  intro i
  induction i with
  | zero =>
    intro _
    change x<2^H
    omega
  | succ i ih =>
    intro h
    have g := ih (by omega)
    rw [sumar i 1]
    change T (iterar i x)<_
    by_cases o : iterar i x%2=0
    · unfold T; split <;> omega
    obtain ⟨r,d,e,w⟩ := rachaGeneral g (by omega)
    rw [← sumar] at e w
    have := (parHasta b p (i+r) (by omega) e).1
    omega

theorem racha (g : y<2^(8*k)) (o : y%2=1) :
    ∃ r, r≤8*k ∧ iterar r y%2=0 ∧ T y≤iterar r y := rachaGeneral g o

theorem localmente (b : x≤M) (c : escala M k)
    (p : ∀ j, j≤L+8*k → Limpio M (iterar j x)) :
    ∀ i, i≤L → iterar i x<2^(8*k) := localGeneral b c p

theorem repite (a : 0<x) (b : x≤M) (c : escala M k)
    (p : ∀ j, j≤plazo k → Limpio M (iterar j x)) :
    ∃ i j, i<j ∧ j≤limite k ∧ iterar i x=iterar j x := by
  have v := localmente (L:=limite k) b c p
  apply Classical.byContradiction
  intro e
  have q : Distintos x (limite k+1) := fun i j o t w => e ⟨i,j,o,by omega,w⟩
  have := longitud a (fun i y => v i (by omega)) q
  omega

theorem detectar (a : 0<x) (b : x≤M) (c : escala M k)
    (e : Evento M (iterar j x) n) (p : ∀ i, i<j → Limpio M (iterar i x)) :
    j≤plazo k := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨u,v,w,g,y⟩ := repite a b c (fun i r => p i (by omega))
  have t : Antes x (iterar j x) j := by
    intro i l r
    have b := p i l
    rw [r] at b
    exact b n e
  unfold plazo at h
  exact sinVuelta (show iterar j x=iterar j x from rfl) t w (by omega) y

theorem finito (a : 0<x) (b : x≤M) (c : escala M k) :
    Cabe M x ↔ ∀ j, j≤plazo k → Limpio M (iterar j x) := by
  constructor
  · exact fun h j _ i t => Nat.not_lt_of_ge (h j i (by rw [sumar]; exact t.2)) t.1
  intro h
  apply ausencia.mpr
  rintro n ⟨j,t,p⟩
  exact h j (detectar a b c t p) n t

end PlazoMarca
#print axioms PicoOrdinario.parHasta
#print axioms PlazoMarca.localmente
#print axioms PlazoMarca.repite
#print axioms PlazoMarca.detectar
#print axioms PlazoMarca.finito
