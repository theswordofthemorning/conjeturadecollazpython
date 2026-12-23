import CodexBPreimagenesConRelevo
/- Codex B · Si el punto de llegada es lo bastante bajo, las
   rutas antiguas se enlazan antes de llegar a él. Podemos cambiar
   un origen por el mínimo antiguo sin sobrepasar ese punto. -/
namespace CodexBDestinoFijoDeLasUves
open Salidas (iterar sumar T)
open CodexBRedPorPrimerCorte (alcanza concatena comienza)
open CodexBVentanaPorCortes (visto contiene)
open CodexBTextoDeUves (enlace Pieza lee)
open CodexBRedDeOmar (Misma)
open CodexBRutaAbierta (Ruta)
open CodexBPuntoComunDeLasUves (viaja)
open CodexBEncuentroDieciseis (viajero)
open CodexBPreimagenesConRelevo (llega)
open CodexBUltimoBrazo (V)
attribute [local irreducible] T iterar QuinceMenos.pendientes
variable {x y z v n i : ℕ} {d : Pieza}

theorem pieza (g : enlace d x y) :
    viajero x ∧ viajero y ∧ ∃ k≤28, iterar k (T x)=T y := by
  obtain ⟨p,q,k,l,e⟩ := viaja g
  refine ⟨p,q,k,l,?_⟩
  have a := CodexBNudoDeV.cuatro (CodexBEncuentroDieciseis.en q)
  have h : iterar (k+1) x=T y := by
    rw [sumar,e]
    simp only [iterar,T,V]
    split_ifs <;> omega
  rwa [iterar] at h

theorem inicio (p : viajero x) : llega x (T x) :=
  ⟨1,contiene p (by decide),by rw [iterar,iterar]⟩

theorem hasta (p : Ruta x v n) : llega (T x) (T v) := by
  obtain ⟨L,b,c,a⟩ := p
  clear b c
  induction L generalizing x with
  | nil => rw [lee] at a;rw [a];exact comienza _ _
  | cons d L ih =>
    rw [lee] at a
    obtain ⟨y,h,g⟩ := a
    obtain ⟨q,_,k,l,e⟩ := pieza h
    refine concatena ⟨k,?_,e⟩ (ih g)
    intro i u
    exact ⟨x,q,i+1,by omega,by rw [iterar]⟩

theorem sigue (a : llega x z) (l : 2^29*z<x) (b : i≤29) :
    llega (iterar i x) z := by
  obtain ⟨j,d,e⟩ := a
  have t : i≤j := by
    by_contra! h
    have r := (CodexBSinRadioDeEncuentro.acota j x).1
    rw [e] at r
    exact l.not_ge (r.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
  exact ⟨k,((CodexBRedPorPrimerCorte.separa _ _ _ _).mp d).2,by rwa [←sumar]⟩

theorem pasa (p : Ruta x v n) (a : llega x z) (l : 2^29*z<x) :
    llega (T v) z := by
  obtain ⟨L,u,f,h⟩ := p
  clear u f
  induction L generalizing x with
  | nil =>
    rw [lee] at h
    rw [←h]
    simpa only [iterar] using sigue a l (by decide : 1≤29)
  | cons d L ih =>
    rw [lee] at h
    obtain ⟨y,b,g⟩ := h
    obtain ⟨_,q,k,f,e⟩ := pieza b
    have u := sigue a l (by omega : k+1≤29)
    rw [iterar,e] at u
    exact ih (concatena (inicio q) u) (l.trans (CodexBSufijoDeCinco.orden b)) g

theorem conserva (p : viajero y) (h : Misma y x) (a : llega x z) (l : 2^29*z<x) :
    llega y z := by
  obtain ⟨_,_,_,r,t⟩ := h
  exact concatena (concatena (inicio p) (hasta r)) (pasa t a l)

end CodexBDestinoFijoDeLasUves
#print axioms CodexBDestinoFijoDeLasUves.hasta
#print axioms CodexBDestinoFijoDeLasUves.pasa
#print axioms CodexBDestinoFijoDeLasUves.conserva
