import CodexBParejaFranja

/- Codex B · El doble de un récord de T es una V del mapa clásico.
   Se prueba el paso por la entrada impar con el reloj clásico. -/
namespace CodexBUveReal
open Salidas Reinicios CodexBRecordPrecio CodexBVertice IgualdadIdentitaria
open CodexBFranja CodexBArbolCima CodexBPrimerExceso CodexBIdentidad
open CodexBParejaFranja CodexBPermanentePrecio
variable {x z m v P i j r k a d : ℕ}

def Pasa (z P : ℕ) := ∃ n, camino n z=impar (2*P) ∧
    camino (n+1) z=2*P ∧ camino (n+2) z=P

theorem atajo (x n : ℕ) : camino (n+peso n x) x=iterar n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CodexBImparesDistintos.peso_uno,CodexBVisita.paso,
      show n+1+(peso n x+iterar n x%2)=n+peso n x+1+iterar n x%2 by omega]
    by_cases h : iterar n x%2=0
    · rw [h,add_zero,camino_mas_uno,ih,paso_par h,T,ite_eq_left h]
    rw [show iterar n x%2=1 by omega,camino_mas_uno,camino_mas_uno,ih,
      paso_impar (show iterar n x%2=1 by omega),paso_par (by omega),T,ite_eq_right h]

theorem atraviesa (e : T (iterar r x)=P) (q : iterar r x<P) :
    EsV (2*P) ∧ Pasa x P := by
  have l : iterar r x%2=1 := by unfold T at e;split at e <;> omega
  have g : 2*P=3*iterar r x+1 := by unfold T at e;split at e <;> omega
  refine ⟨by unfold EsV;omega,r+peso r x,?_,?_,?_⟩
  · rw [atajo];unfold impar;omega
  · rw [camino_mas_uno,atajo,paso_impar l,g]
  rw [camino_mas_uno,camino_mas_uno,atajo,paso_impar l,←g,paso_par (by omega)]
  omega

theorem salida (h : Par m v) (e : iterar a m=iterar d v)
    (r : Record v j) (u : iterar j v=P)
    (w : 2^a*m+2^d*v<P) :
    Fisico P m ∧ Precio P v ∧ owner P=m ∧ EsV (2*P) ∧ Pasa (iterar d v) P := by
  have p := h.2.1.1
  have l : d<j := by
    by_contra! c
    have g := (CodexBReservaCaja.cota v j).trans (Nat.mul_le_mul_right v
      (Nat.pow_le_pow_right (by decide) c))
    omega
  obtain ⟨i,t⟩ := Nat.exists_eq_add_of_le l
  have q := supera p (by omega : d+i≤j) (r.2 _ (by omega : d+i<j))
  have g : T (iterar i (iterar d v))=P := by
    rw [←sumar,←CodexBVisita.paso,show d+i+1=j by omega,u]
  rw [sumar,u] at q
  have z := atraviesa g q
  have f := CodexBPermanencia.persiste h.1 (fuga_aux h)
  have b : P=P-1+1 := by omega
  have a' : Zona (P-1) m := CodexBMarcasComunes.despues e (by omega) (by omega)
    (fin (llega p r (u.trans b)))
  have y := Nat.le_mul_of_pos_left m (show 0<2^a by positivity)
  have s := CodexBMarcasPrecio.manda (f (P-1) (by omega)) a'
  have y' : Fisico P m := by
    unfold Fisico
    rwa [←b] at s
  obtain ⟨k,w',_⟩ := hasta y'.2.2.1
  exact ⟨y',u ▸ cabeza h.2.1 r,CodexBEntrada.de_minimo h.1 ⟨k,w'⟩,z⟩
where
  fuga_aux {a b : ℕ} (g : Par a b) : Function.Injective (fun i=>iterar i a) :=
    CodexBEntrada.fuga.mp (fun r=>(CodexBEntrada.fuga.mpr (escapa g.2.1))
      ((CodexBEntrada.clase g.2.2).mp r))

end CodexBUveReal

#print axioms CodexBUveReal.atajo
#print axioms CodexBUveReal.atraviesa
#print axioms CodexBUveReal.salida
