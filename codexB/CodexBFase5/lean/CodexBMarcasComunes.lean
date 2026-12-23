import CodexBMarcasPrecio

/- Codex B · Dos recorridos que empiezan en mínimos distintos pueden
   estar obligados a verse de nuevo en nombres arbitrariamente altos. -/
namespace CodexBMarcasComunes
open Salidas CodexBCima CodexBEntrada CodexBRecorrido CodexBFila CodexBPrimerExceso
open CodexBCadenas CodexBLimiteL CodexBPermanentePrecio CodexBRecordPrecio
open CodexBArbolCima CodexBMarcasPrecio CodexBIdentidad IgualdadIdentitaria
variable {x y m v j i a b : ℕ}

/-- Una llegada por encima de dos prefijos que ya se encontraron
    conserva el sitio de primera salida para ambos. -/
theorem despues (t : iterar i x=iterar j y) (p : 2^i*x≤b) (q : 2^j*y≤b)
    (s : Zona b y) : Zona b x := by
  have l := CodexBPrimeraAcotada.altura (le_refl (2^i)) (le_refl x)
  have r := CodexBPrimeraAcotada.altura (le_refl (2^j)) (le_refl y)
  have u := CodexBPermanencia.tras (i:=j) (fun k h=>(r k h.le).trans q) s
  rw [←t] at u
  exact desde (i:=i) (fun k h=>(l k h.le).trans p) u

theorem desde_minimos (g : Raices.Minimo m) (h : Permanente v) (e : Identicos m v) :
    ∃ B, ∀ j, Cima v j → B < iterar j v →
      ∃ y, Admite y ∧ cima y=iterar j v ∧
        Tramo (iterar j v-1) m y ∧ ∃ i, limite^[i] v=y := by
  obtain ⟨k,l,w⟩ := (shortcut _ _).mp e
  have f := CodexBPermanencia.persiste g (fuga.mp (fun r=>
    (fuga.mpr (escapa h)) ((CodexBEntrada.clase e).mp r)))
  refine ⟨2^k*m+2^l*v,?_⟩
  intro j r q
  let b := iterar j v-1
  have t : iterar j v=b+1 := by unfold b;omega
  have a := despues w (b:=b) (by unfold b;omega) (by unfold b;omega)
    (fin (llega h.1 r.1 t))
  have z := Nat.le_mul_of_pos_left m (show 0<2^k by positivity)
  have u := manda (f b (by unfold b;omega)) a
  obtain ⟨y,p,c,n,d⟩ := marca h r
  exact ⟨y,p,c,lider_hasta u p (c.trans t),n,d⟩

def Coincide (m v y : ℕ) :=
  Admite y ∧ (∃ i, L^[i] m=y) ∧ (∃ i, limite^[i] v=y)

theorem altas (g : Raices.Minimo m) (h : Permanente v) (e : Identicos m v)
    (N : ℕ) : ∃ y, N<cima y ∧ Coincide m v y := by
  obtain ⟨B,w⟩ := desde_minimos g h e
  obtain ⟨j,t,l⟩ := arbitraria h.1 (fuga.mpr (escapa h)) (N+B)
  obtain ⟨y,p,c,⟨i,q,_⟩,r⟩ := w j t (by omega)
  exact ⟨y,by omega,p,⟨i,q⟩,r⟩

theorem misma_clase (p : 0<x) (r : ¬Repite x) :
    ∃ m v, Identicos x m ∧ Raices.Minimo m ∧ Identicos x v ∧ Permanente v ∧
      ∀ N, ∃ y, N<cima y ∧ Coincide m v y := by
  obtain ⟨v,a,h⟩ := CodexBCentroFuga.minimo p r
  obtain ⟨m,g,w,_⟩ := Raices.existe p
  exact ⟨m,v,w,g,a,h,altas g h (identicos_trans (identicos_symm w) a)⟩

end CodexBMarcasComunes

#print axioms CodexBMarcasComunes.despues
#print axioms CodexBMarcasComunes.desde_minimos
#print axioms CodexBMarcasComunes.altas
#print axioms CodexBMarcasComunes.misma_clase
