import ClasificaDesfase

/-!
  Un único acierto sirve para todos los destinos C^k m de la cola.
  Se conservan las dos bandas para el primer paso por esos destinos.
-/
namespace Desfase
open Finset CollatzLocal IgualdadIdentitaria Raices Lector
variable {a b c d e i j k m n r t x y z B D H K M N T : ℕ}
variable {P Q : ℕ → Prop}

theorem cita (h : buena y) :
    ∃ i≤largo y, ∃ j≤doble y, collatz^[i] y=collatz^[j] (etiqueta y) := by
  have he : 0<etiqueta y := h.1.1.1
  exact (lectura.mp (leido (x:=y) (a:=largo y) (b:=doble y) (d:=doble y) he.ne')).2.2

theorem previa (h : buena y) (hj : j≤doble y)
    (he : collatz^[i] y=collatz^[j] (etiqueta y)) : breve y < i := by
  have hp : 0<etiqueta y := h.1.1.1
  have hm : etiqueta y∈Letras.candidatos (doble y) :=
    (lectura.mp (leido (x:=y) (a:=largo y) (b:=doble y) (d:=doble y) hp.ne')).1
  apply lt_of_not_ge
  intro hi
  exact (vacio (x:=y) (a:=breve y) (b:=doble y) (d:=doble y)).mp h.2.1
    ⟨etiqueta y,lectura.mpr ⟨hm,hp,i,hi,j,hj,he⟩⟩

theorem ciclica (h : buena y) (hr : Futuro.repite (etiqueta y)) (hk : doble y≤k) :
    (∃ i≤largo y+doble y, collatz^[i] y=collatz^[k] (etiqueta y)) ∧
      ∀ t, collatz^[t] y=collatz^[k] (etiqueta y) → breve y<t := by
  have hv := h.2.2 h.1 hr
  obtain ⟨i,hi,j,hj,he⟩ := cita h
  obtain ⟨t,ht,hg⟩ := llega hv he hj hk
  refine ⟨⟨t,by omega,hg⟩,?_⟩
  obtain ⟨s,_,hs,hsi⟩ := recorta hv hk (Nat.zero_le _)
  exact fun _ hu => previa h (by simpa using hs : s≤doble y) (hu.trans hsi.symm)

theorem fuga (h : buena y) (hr : ¬Futuro.repite (etiqueta y)) (hk : doble y≤k) :
    (∃ i≤largo y+k, collatz^[i] y=collatz^[k] (etiqueta y)) ∧
      ∀ t, collatz^[t] y=collatz^[k] (etiqueta y) →
        breve y+k<t+doble y ∧ t≤largo y+k := by
  obtain ⟨i,hi,j,hj,he⟩ := cita h
  have hv := previa h hj he
  refine ⟨⟨i+(k-j),by omega,prolonga he (hj.trans hk)⟩,?_⟩
  intro t ht
  have hu := diferencia hr he ht
  omega

def salida (y : ℕ) := largo y - breve y + 2*doble y
def ciclo (y k : ℕ) : Bool :=
  (List.range (largo y+doble y+1)).any fun i => camino i y == camino k (etiqueta y)

theorem prueba : ciclo y k ↔ ∃ i≤largo y+doble y, collatz^[i] y=collatz^[k] (etiqueta y) := by
  simp only [ciclo,List.any_eq_true,List.mem_range,beq_iff_eq,reloj,Nat.lt_succ_iff]

theorem clasifica (h : buena y) (hk : salida y≤k) :
    ciclo y k ↔ Futuro.repite (etiqueta y) := by
  have hd : doble y≤k := by unfold salida at hk;omega
  refine ⟨fun hc => ?_,fun hr => prueba.mpr (ciclica h hr hd).1⟩
  by_contra hr
  obtain ⟨t,ht,he⟩ := prueba.mp hc
  have hu := ((fuga h hr hd).2 t he).1
  unfold salida at hk
  omega

#print axioms cita
#print axioms previa
#print axioms ciclica
#print axioms fuga
#print axioms clasifica
end Desfase
