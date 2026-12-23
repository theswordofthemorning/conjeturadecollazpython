import CodexBTrasladaPar

/- Codex B · Dos subfamilias infinitas de los dos padres indicados.
   Los pasos son exactamente 589824 por una potencia de dos.
   La V inicial, los padres y ambas fechas clásicas son datos. -/
namespace CodexBVParalela
open Salidas Reinicios CodexBResiduoTrazo CodexBRelojMixto CodexBTrazo
open CodexBVPrescrita CodexBVertice CodexBPrimeraV CodexBParEquilibrado
open IgualdadIdentitaria CodexBTrasladaPar
variable {v m n r s : ℕ}

def fila (m x t : ℕ) := x+2^(m-18)*9*t
def uve (v t : ℕ) := v+2*3^21*t

def Realiza (v m n r s x y : ℕ) :=
  Desde 16 2 r x ∧ Desde 16 2 s y ∧
  camino (m-1) x=2*v ∧ camino (n-1) y=impar v ∧
  camino m x=v ∧ camino n y=v ∧ Unico x y m n ∧
  Trazo (m-18) 19 x (v/2) ∧ Trazo (n-18) 19 y (v/2)

theorem paralelas (g : EsV v) (h : Abierta v)
    (p : 239022≤m) (q : 239022≤n) (l : r<589824) (k : s<589824) :
    ∃ x y, ∀ t, Realiza (uve v t) m n r s (fila m x t) (fila n y t) := by
  let d := m-41
  let e := n-41
  obtain ⟨x,y,a⟩ := progresiones g h (J:=16) (K:=2) (w:=18) (H:=238977)
    (d:=d) (e:=e) (fun _=>CodexBComunes18.dieciocho)
    (by unfold d;omega) (by unfold e;omega) (by decide) (by decide) l k
  have u : rama d 18=m-18 := by unfold rama d;omega
  have z : rama e 18=n-18 := by unfold rama e;omega
  refine ⟨x,y,fun t=>?_⟩
  obtain ⟨b,c,f,w,j⟩ := a t
  obtain ⟨i,o,y1,y2,mn⟩ := clasica f
  have b1 : fecha d 18=m := by unfold fecha d;omega
  have b2 : fecha e 18=n := by unfold fecha e;omega
  have m1 : m-1+1=m := by omega
  have n1 : n-1+1=n := by omega
  simp only [corre,u,z,b1,b2,m1,n1] at b c i o y1 y2 mn w j
  exact ⟨b,c,i,o,y1,y2,mn,w,j⟩

theorem paso (p : 34≤m) : 2^(m-18)*9=589824*2^(m-34) := by
  rw [show m-18=16+(m-34) by omega,pow_add]
  ring

theorem igual (g : EsV v) (h : Abierta v)
    (p : 239022≤m) (l : r<589824) (k : s<589824) :
    ∃ x y, x≠y ∧ ∀ t,
      Realiza (uve v t) m m r s (fila m x t) (fila m y t) ∧
      (fila m x t:ℤ)-fila m y t=(x:ℤ)-y := by
  obtain ⟨x,y,a⟩ := paralelas g h p p l k
  refine ⟨x,y,?_,fun t=>⟨a t,?_⟩⟩
  · intro f
    have e := (a 0).2.2.2.2.2.2.1 0 (by omega) 0 (by omega) (by rw [f])
    omega
  unfold fila
  push_cast
  ring

end CodexBVParalela

#print axioms CodexBVParalela.paralelas
#print axioms CodexBVParalela.paso
#print axioms CodexBVParalela.igual

