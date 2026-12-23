import CodexBRepresentantesFinitos

/- Codex B · Qué ve la lista finita. Todas las clases de
   positivos tienen representantes en la red. Incluso dentro
   de una misma clase hay viajeros de radios arbitrariamente altos.
   La clase del 1 se representa ya a radio cero. -/
namespace CodexBPrimerRadioDeClase
open Salidas (iterar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBIdentidad (shortcut)
open CodexBRepresentantesFinitos
open CodexBCartografia (marca anota ventana)
open CodexBOrdenDeLaBola (Lectura Compatible)
open CodexBComparacionDeRutas (valor mide)
open CodexBLeeElCentro (minimo alto)
open CodexBUnoOInfinitos (antes)
open CodexBOrdenDelMapa (limite)
open CodexBRedEnUno (radio)
open IgualdadIdentitaria Hienas
variable {x y R : ℕ}
set_option maxRecDepth 45000
set_option maxHeartbeats 7000000

theorem datos : viajero 159 ∧ iterar 37 159 = iterar 35 159 ∧
    2^35*3^peso 37 159<2^37*3^peso 35 159 := by
  unfold viajero
  decide +kernel

attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes

theorem cambia (h : viajero y) {i j : ℕ} (p : i≤45) (q : j≤45)
    (g : iterar i y = iterar j y) (e : 2^j*3^peso i y<2^i*3^peso j y) :
    minimo y=0 := by
  by_contra! d
  let u := marca y i-marca y j
  have C := (antes h (R:=0)).mp (by omega)
  have f : anota y i y j u := ⟨g,rfl⟩
  have a : Lectura 0 y y u := .inr
    ⟨⟨0,le_rfl,0,.cero _⟩,y,u,0,⟨h,h,i,j,p,q,f⟩,⟨0,le_rfl,.cero _⟩,(add_zero u).symm⟩
  have b : Lectura 0 y y 0 := .inl ⟨0,le_rfl,.cero _⟩
  have l := C a b le_rfl
  rw [mide f,show valor 0=0 by simp [valor]] at l
  exact (CodexBImparAntesDeInvertir.angulos e).not_ge (sub_nonpos.mp l)

theorem testigo : Lista 0 159 ∧ Identicos 159 1 :=
  ⟨⟨datos.1,(cambia datos.1 (by decide : 37≤45) (by decide : 35≤45) datos.2.1 datos.2.2).le⟩,
    CodexBCartaEnUno.lab _ (by decide) (by decide)⟩

theorem base (p : 0<x) : primero x=0 ↔ Identicos x 1 := by
  constructor
  · intro f
    obtain ⟨y,t,h,e⟩ := realiza p
    by_contra g
    have b := alto t (fun u=>g (identicos_trans h u))
    omega
  intro g
  exact Nat.eq_zero_of_le_zero ((minimo_clase p).mpr
    ⟨159,testigo.1,identicos_trans g (identicos_symm testigo.2)⟩)

theorem suelo (p : 0<x) (a : ¬Identicos x 1) : 11<primero x := by
  obtain ⟨y,t,h,e⟩ := realiza p
  rw [←e]
  exact alto t (fun u=>a (identicos_trans h u))

theorem externo (h : CodexBCartaEnUno.Tramo (2^71)) (p : 0<x)
    (a : ¬Identicos x 1) : 1268981416<primero x := by
  obtain ⟨y,t,g,e⟩ := realiza p
  rw [←e]
  exact CodexBLeeElCentro.grande h t (fun u=>a (identicos_trans g u))

theorem resuelve (g : R≤11) : Baja R ↔ Collatz := by
  rw [←descenso]
  constructor
  · intro c x p
    apply (llega_a_1_iff _).mpr
    by_contra w
    have := (minimo_clase p).mpr (c x p)
    have := suelo p w
    omega
  intro c x p
  exact (minimo_clase p).mp (by rw [(base p).mpr ((llega_a_1_iff _).mp (c x p))];omega)

theorem sin_cota (p : 0<x) (R B : ℕ) :
    ∃ y, B<y ∧ viajero y ∧ Identicos x y ∧ R<minimo y := by
  obtain ⟨t,e,f⟩ := CodexBFilasEnteras.cada (by decide : 0<589824) p 0
    (limite (radio R)+B)
  obtain ⟨k,g⟩ := f 0 le_rfl 27 (by decide)
  have v := CodexBInversionEnCadaClase.en_padre t
  refine ⟨_,by omega,v,(shortcut _ _).mpr ⟨k,k,g⟩,?_⟩
  by_contra! l
  have := acota (show Lista R _ from ⟨v,l⟩)
  omega

end CodexBPrimerRadioDeClase
#print axioms CodexBPrimerRadioDeClase.datos
#print axioms CodexBPrimerRadioDeClase.testigo
#print axioms CodexBPrimerRadioDeClase.base
#print axioms CodexBPrimerRadioDeClase.suelo
#print axioms CodexBPrimerRadioDeClase.externo
#print axioms CodexBPrimerRadioDeClase.resuelve
#print axioms CodexBPrimerRadioDeClase.sin_cota
