import CodexBLecturaEnDosProgresiones

/- Codex B · En cada producto de progresiones y dentro de una sola
   clase ordinaria se obtienen las dos respuestas a la pregunta por
   un vector. En particular ocurre en la clase conocida de 159. -/
namespace CodexBDosRespuestasSiempre
open CodexBEncuentroDieciseis (viajero grande)
open CodexBCualquierProgresion (sub)
open CodexBCartografia
open CodexBLecturaEnDosProgresiones (todas)
open CodexBCoordenadasEn45 (completa)
open IgualdadIdentitaria (Identicos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {a b m n w : ℕ}
set_option maxHeartbeats 1300000

def Respuesta (w : ℕ) (u : Coordenadas) (D : Prop) (x y : ℕ) :=
    viajero x ∧ viajero y ∧ Identicos x w ∧ Identicos y w ∧
      (mapa (ventana 45) x y u ↔ D)

theorem alterna (p : viajero a) (q : viajero b) (s : 0<m) (t : 0<n)
    (l : viajero w) (u : Coordenadas) (D : Prop) :
    ∃ x∈sub a m, ∃ y∈sub b n, Respuesta w u D x y := by
  by_cases d : D
  · obtain ⟨x,h,y,k,r,f,g,e,v⟩ := todas p q s t l u
    refine ⟨x,h,y,k,r,f,g,e,iff_of_true ?_ d⟩
    rw [v,sub_self]
    exact ⟨0,.cero _⟩
  obtain ⟨x,h,y,k,r,f,g,e,v⟩ := todas p q s t l (u-(1,0))
  refine ⟨x,h,y,k,r,f,g,e,iff_of_false ?_ d⟩
  rw [v,sub_sub_cancel,completa l l le_rfl]
  intro j
  have z := CodexBFilasDiferentes.horizontal (by have := grande l;omega : 0<w) j rfl
  exact absurd z (by decide)

theorem extiende (p : viajero a) (m B : ℕ) : viajero (a+589824*(m*B)) := by
  unfold viajero;rw [Nat.add_mul_mod_self_left];exact p

theorem lejos (s : 0<m) (B : ℕ) {x : ℕ} (h : x∈sub (a+589824*(m*(B+1))) m) :
    B<x ∧ x≡a [MOD m] := by
  obtain ⟨i,rfl⟩ := h
  have t := Nat.le_mul_of_pos_left (B+1) s
  refine ⟨by omega,?_⟩
  rw [show a+589824*(m*(B+1))+589824*(m*i)=a+m*(589824*(B+1+i)) by ring]
  exact Nat.add_mul_mod_self_left _ _ _

theorem residuos (p : viajero a) (q : viajero b) (s : 0<m) (t : 0<n)
    (l : viajero w) (u : Coordenadas) (D : Prop) (B : ℕ) :
    ∃ x>B, ∃ y>B, x≡a [MOD m] ∧ y≡b [MOD n] ∧ Respuesta w u D x y := by
  obtain ⟨x,h,y,k,r⟩ := alterna (extiende p m (B+1)) (extiende q n (B+1)) s t l u D
  exact ⟨x,(lejos s B h).1,y,(lejos t B k).1,(lejos s B h).2,(lejos t B k).2,r⟩

theorem filas (p : viajero a) (q : viajero b) (s : 0<m) (t : 0<n)
    (D : Prop) (B : ℕ) :
    ∃ x>B, ∃ y>B, x≡a [MOD m] ∧ y≡b [MOD n] ∧ viajero x ∧ viajero y ∧
      Identicos x 1 ∧ Identicos y 1 ∧ (CodexBIgualdadDeFilas.mismaFila x y ↔ D) := by
  obtain ⟨x,h,y,k,r,f,g,e,l,j,v⟩ := residuos p q s t CodexBSumidero159.datos.1 0 D B
  have b₁ : Identicos 159 1 :=
    (CodexBAlturasCerradas.igual_primero 159).mpr ⟨36,CodexBSumidero159.datos.2.2.2.1⟩
  refine ⟨x,h,y,k,r,f,g,e,IgualdadIdentitaria.identicos_trans l b₁,
    IgualdadIdentitaria.identicos_trans j b₁,?_⟩
  rwa [CodexBIgualdadDeFilas.exacta g e,←CodexBIgualdadDeFilas.cero,
    ←completa g e (le_refl 45)]

end CodexBDosRespuestasSiempre
#print axioms CodexBDosRespuestasSiempre.alterna
#print axioms CodexBDosRespuestasSiempre.extiende
#print axioms CodexBDosRespuestasSiempre.lejos
#print axioms CodexBDosRespuestasSiempre.residuos
#print axioms CodexBDosRespuestasSiempre.filas
