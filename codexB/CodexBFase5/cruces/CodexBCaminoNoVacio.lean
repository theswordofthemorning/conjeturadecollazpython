import CodexBDosEspeciales

/- Codex B · En ausencia de salida de 14, todo prefijo no
   vacío empieza por una salida de 28. Al llegar a 33279 no
   se puede continuar como si fuese aún parte del prefijo. -/
namespace CodexBCaminoNoVacio
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBTextoDeUves CodexBSeparaLosTrece
open CodexBPrefijoDeOnce CodexBCuatroDescartes CodexBNudoCorto
open CodexBSubfamiliasDelCruce CodexBCongruenciaDelCruce
open CodexBNudoDeV (En dentro origen)
open CodexBCuentaCatorce (emite)
open CodexBCopiaDelCamino (Par esta prefijo menor llegada)
open CodexBProyeccionBinaria (esquina copia)
variable {r s t x y z b w : ℕ} {L : List Pieza}

def ConPaso (x : ℕ) := ∃ r t y z L, Nudo r t x y ∧ lee L y z ∧
    largo L≤2 ∧ Debil L ∧ Final z

theorem termina : ¬Admite 33279 := by
  rintro ⟨r,_,_,_,g,_⟩
  rw [encaja,show iterar 16 33279=269873 by decide +kernel,coef,CodexBCongruenciaDelCruce.suma] at g
  split_ifs at g <;> omega

attribute [local irreducible] T iterar peso QuinceMenos.pendientes

theorem primer (p : En r x) (v : ¬emite r) (m : ¬Admite r) (a : Camino x) :
    ConPaso x := by
  obtain ⟨z,L,c,l,i,f⟩ := a
  cases L with
  | nil =>
    rw [lee] at c
    subst z
    obtain ⟨t,_,_,_,g,h,_⟩ := f
    have u := p.2.symm.trans h.1.2
    exact (m (u.symm ▸ g)).elim
  | cons d L =>
    obtain ⟨y,g,h⟩ : ∃ y, enlace d x y ∧ lee L y z := c
    have j := ((paso_inicial g h).mp i).2
    cases d with
    | una t s =>
      rw [enlace] at g
      have u := g.1.2.symm.trans p.2
      subst t
      exact (v (CodexBTransportaCatorce.emisor g)).elim
    | dos t s =>
      rw [largo,paso] at l
      exact ⟨_,_,_,_,_,g,h,by omega,j,f⟩

theorem imposible (g : Nudo r 33279 x b) : ¬ConPaso x := by
  rintro ⟨m,t,y,z,L,a,h,_,v,f⟩
  obtain ⟨rfl,rfl⟩ := adelante g a
  cases L with
  | nil =>
    rw [lee] at h
    subst z
    obtain ⟨u,_,_,_,j,c,_⟩ := f
    have e := c.1.2.symm.trans g.2.1.2
    subst u
    exact termina j
  | cons d L =>
    obtain ⟨y,c,k⟩ : ∃ y, enlace d _ y ∧ lee L y z := h
    have e := ((paso_inicial c k).mp v).1
    rw [g.2.1.2] at e
    exact absurd e (by decide +kernel)

theorem copia_paso (p : En r x) (h : iterar 16 y ≡ iterar 16 x [MOD 2^98])
    (m : ConPaso y) : ConPaso x := by
  obtain ⟨a,t,u,z,L,g,f,l,v,q⟩ := m
  obtain ⟨w,c,i⟩ := CodexBTransportaVeintiocho.transfiere (b:=70) g p h
  obtain ⟨k,e⟩ := esquina i
  have b : Par u w 70 := ⟨copia (esta g.2.1) (esta c.2.1) k,e⟩
  obtain ⟨K,j,a1,a2,a3,a4,a5⟩ := prefijo f (esta c.2.1) (menor b (by omega)) v
  exact ⟨_,_,_,_,_,c,a1,by omega,a3,llegada q a4 a5⟩

theorem camino (p : En r x) (i : peso 16 r=11) (m : ConPaso x) : Camino x := by
  obtain ⟨a,t,y,z,L,g,f,l,v,q⟩ := m
  refine ⟨z,.dos a t::L,⟨y,g,f⟩,by rw [largo,paso];omega,?_,q⟩
  exact (paso_inicial (d:=.dos a t) g f).mpr ⟨by rwa [p.2],v⟩

theorem caso (p : Padre r) (a : Admite r) :
    ∃ i, Abierto (P r i) ∧ ¬ConPaso (P r i) := by
  obtain ⟨x,z,g,f⟩ := CodexBTrasladoDeFilas.origen p (tres p padres.2.1 rfl)
  obtain ⟨b,w,c⟩ := separa f
  have l : Camino x := ⟨x,[],rfl,by rw [largo];decide,rfl,r,b,3375,z,a,w,c⟩
  refine ⟨x/589824,?_⟩
  rw [←origen w.1]
  exact ⟨⟨CodexBExtremosDeRama.inicial g,aplica (.inr (.inr (.inl l)))⟩,imposible w⟩

end CodexBCaminoNoVacio
#print axioms CodexBCaminoNoVacio.termina
#print axioms CodexBCaminoNoVacio.imposible
#print axioms CodexBCaminoNoVacio.copia_paso
#print axioms CodexBCaminoNoVacio.caso
