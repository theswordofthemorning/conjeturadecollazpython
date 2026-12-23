import CodexBVRepetidas
import CodexBPrimeraV

/- Codex B · Dos V consecutivas, ocho pasos clásicos, primer cruce
   en 54q+22. Ningún encuentro previo, aun con fechas distintas. -/
namespace CodexBOchoPasos
open IgualdadIdentitaria CodexBPrimeraV CodexBVRepetidas CodexBVertice
def A (q : ℕ) := 384*q+148
def B (q : ℕ) := 384*q+154
def centro (q : ℕ) := 54*q+22

theorem seguidas (q : ℕ) : A q=V (64*q+24) ∧ B q=V (64*q+24+1) ∧ centro q=V (9*q+3) := by
  unfold A B centro V
  omega

theorem izquierda (q : ℕ) : Brazo (54*q+22) (18*q+7) (384*q+148) 7 := by
  have e0 : camino 0 (384*q+148)=384*q+148 := rfl
  have e1 : camino 1 (384*q+148)=192*q+74 := by
    rw [show 1=(0:ℕ)+1 by decide,camino_mas_uno,e0,paso_par (by omega)]
    omega
  have e2 : camino 2 (384*q+148)=96*q+37 := by
    rw [show 2=(1:ℕ)+1 by decide,camino_mas_uno,e1,paso_par (by omega)]
    omega
  have e3 : camino 3 (384*q+148)=288*q+112 := by
    rw [show 3=(2:ℕ)+1 by decide,camino_mas_uno,e2,paso_impar (by omega)]
    omega
  have e4 : camino 4 (384*q+148)=144*q+56 := by
    rw [show 4=(3:ℕ)+1 by decide,camino_mas_uno,e3,paso_par (by omega)]
    omega
  have e5 : camino 5 (384*q+148)=72*q+28 := by
    rw [show 5=(4:ℕ)+1 by decide,camino_mas_uno,e4,paso_par (by omega)]
    omega
  have e6 : camino 6 (384*q+148)=36*q+14 := by
    rw [show 6=(5:ℕ)+1 by decide,camino_mas_uno,e5,paso_par (by omega)]
    omega
  have e7 : camino 7 (384*q+148)=18*q+7 := by
    rw [show 7=(6:ℕ)+1 by decide,camino_mas_uno,e6,paso_par (by omega)]
    omega
  refine ⟨e7,by unfold paso;split <;> omega,?_⟩
  intro i l
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem derecha (q : ℕ) : Brazo (54*q+22) (2*(54*q+22)) (384*q+154) 7 := by
  have e0 : camino 0 (384*q+154)=384*q+154 := rfl
  have e1 : camino 1 (384*q+154)=192*q+77 := by
    rw [show 1=(0:ℕ)+1 by decide,camino_mas_uno,e0,paso_par (by omega)]
    omega
  have e2 : camino 2 (384*q+154)=576*q+232 := by
    rw [show 2=(1:ℕ)+1 by decide,camino_mas_uno,e1,paso_impar (by omega)]
    omega
  have e3 : camino 3 (384*q+154)=288*q+116 := by
    rw [show 3=(2:ℕ)+1 by decide,camino_mas_uno,e2,paso_par (by omega)]
    omega
  have e4 : camino 4 (384*q+154)=144*q+58 := by
    rw [show 4=(3:ℕ)+1 by decide,camino_mas_uno,e3,paso_par (by omega)]
    omega
  have e5 : camino 5 (384*q+154)=72*q+29 := by
    rw [show 5=(4:ℕ)+1 by decide,camino_mas_uno,e4,paso_par (by omega)]
    omega
  have e6 : camino 6 (384*q+154)=216*q+88 := by
    rw [show 6=(5:ℕ)+1 by decide,camino_mas_uno,e5,paso_impar (by omega)]
    omega
  have e7 : camino 7 (384*q+154)=108*q+44 := by
    rw [show 7=(6:ℕ)+1 by decide,camino_mas_uno,e6,paso_par (by omega)]
    omega
  refine ⟨by rw [e7];omega,by unfold paso;split <;> omega,?_⟩
  intro i l
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem ocho (q : ℕ) :
    camino 8 (A q)=centro q ∧ camino 8 (B q)=centro q ∧ Unico (A q) (B q) 8 8 :=
  ⟨extremo (izquierda q),extremo (derecha q),
    primera (izquierda q) (derecha q) (by omega)⟩

theorem une (q : ℕ) : Identicos (A q) (B q) :=
  ⟨8,8,(ocho q).1.trans (ocho q).2.1.symm⟩

end CodexBOchoPasos
#print axioms CodexBOchoPasos.seguidas
#print axioms CodexBOchoPasos.ocho
#print axioms CodexBOchoPasos.une
