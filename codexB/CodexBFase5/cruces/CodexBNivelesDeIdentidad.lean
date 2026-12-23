import CodexBPrimerRadioDeClase

/- Codex B · El radio de identificación no salta más de una
   unidad por enlace. Cada clase vive en exactamente todos los
   niveles desde su primer representante. Basta un nivel finito
   común en lugar de una unión de niveles. -/
namespace CodexBNivelesDeIdentidad
open CodexBEncuentroDieciseis (viajero)
open CodexBRepresentantesFinitos
open CodexBPrimerRadioDeClase (sin_cota)
open CodexBIdentidad (shortcut)
open CodexBCartografia (Coordenadas Ruta enlace ventana camino pega gira)
open CodexBComparacionDeRutas (valor suma)
open CodexBOrdenDeLaBola (Hilo Lectura Compatible)
open CodexBLeeElCentro (minimo)
open CodexBUnoOInfinitos (antes)
open CodexBCoordenadasEn45 (registra)
open IgualdadIdentitaria
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z a b R n : ℕ} {u v : Coordenadas}
set_option maxHeartbeats 1400000

theorem lleva (e : enlace (ventana 45) x y v) (p : Hilo R x a u) :
    Hilo (R+1) y a (u+v) := by
  obtain ⟨n,l,r⟩ := p
  exact ⟨n+1,by omega,pega r (camino e)⟩

theorem traslada (e : enlace (ventana 45) x y v) (p : Lectura R x a u) :
    Lectura (R+1) y a (u+v) := by
  rcases p with t|⟨⟨k,l,w,r⟩,z,c,d,f,g,rfl⟩
  · exact .inl (lleva e t)
  exact .inr ⟨⟨_,by omega,_,pega r (camino e)⟩,z,c,d+v,f,lleva e g,add_assoc _ _ _⟩

theorem menor_radio (e : enlace (ventana 45) x y v)
    (p : Compatible (R+1) y) : Compatible R x := by
  intro a b u w c d l
  have h := p (traslada e c) (traslada e d) l
  rwa [suma,suma,add_le_add_iff_right] at h

theorem vecino (e : enlace (ventana 45) x y v) : minimo y≤minimo x+1 := by
  by_contra! l
  exact (lt_irrefl _) ((antes e.1).mpr (menor_radio e ((antes e.2.1).mp l)))

theorem rampa (p : viajero x) (r : Ruta (ventana 45) x y n u) :
    minimo y≤minimo x+n := by
  induction r with
  | cero => omega
  | paso e _ h =>
    have := h e.2.1
    have := vecino e
    omega

def Nivel (R y : ℕ) := viajero y ∧ minimo y=R

theorem intermedio (p : viajero x) (r : Ruta (ventana 45) x y n u)
    (a : minimo x≤R) (b : R≤minimo y) :
    ∃ z, Nivel R z ∧ Identicos x z := by
  induction r with
  | cero => exact ⟨_,⟨p,le_antisymm a b⟩,identicos_refl _⟩
  | @paso x c y k v w e g ih =>
    rcases lt_or_eq_of_le a with l|t
    · have := vecino e
      obtain ⟨z,s,m⟩ := ih e.2.1 (by omega) b
      obtain ⟨_,_,i,j,_,_,f⟩ := e
      exact ⟨z,s,identicos_trans ((shortcut _ _).mpr ⟨i,j,f.1⟩) m⟩
    exact ⟨_,⟨p,t⟩,identicos_refl _⟩

theorem nivel (p : 0<x) :
    primero x≤R ↔ ∃ y, Nivel R y ∧ Identicos x y := by
  rw [minimo_clase p]
  constructor
  · rintro ⟨a,⟨q,t⟩,f⟩
    obtain ⟨b,_,g,k,m⟩ := sin_cota p R 0
    obtain ⟨i,j,d⟩ := (shortcut _ _).mp (identicos_trans (identicos_symm f) k)
    obtain ⟨z,s,l⟩ := intermedio q (registra q g d) t m.le
    exact ⟨z,s,identicos_trans f l⟩
  rintro ⟨y,⟨g,e⟩,t⟩
  exact ⟨y,⟨g,e.le⟩,t⟩

theorem finito (R : ℕ) : Set.Finite {y | Nivel R y} :=
  (finita R).subset fun _ h=>⟨h.1,h.2.le⟩

theorem comun : Finitas ↔ ∃ R, ∀ x, 0<x → ∃ y, Nivel R y ∧ Identicos x y := by
  rw [finitud]
  exact exists_congr (fun _=>forall_congr' fun _=>forall_congr' fun p=>
    (minimo_clase p).symm.trans (nivel p))

theorem baja_uno : Baja R ↔ ∀ x, viajero x → R<minimo x →
    ∃ y, viajero y ∧ Identicos x y ∧ minimo y+1=minimo x := by
  constructor
  · intro h x p l
    have t := (minimo_clase (positiva p)).mpr (descenso.mpr h x (positiva p))
    obtain ⟨y,⟨g,e⟩,v⟩ := (nivel (positiva p)).mp
      (show primero x≤minimo x-1 by omega)
    exact ⟨y,g,v,by omega⟩
  intro h x p l
  obtain ⟨y,t,g,e⟩ := h x p l
  exact ⟨y,t,g,by omega⟩

end CodexBNivelesDeIdentidad
#print axioms CodexBNivelesDeIdentidad.vecino
#print axioms CodexBNivelesDeIdentidad.rampa
#print axioms CodexBNivelesDeIdentidad.intermedio
#print axioms CodexBNivelesDeIdentidad.nivel
#print axioms CodexBNivelesDeIdentidad.finito
#print axioms CodexBNivelesDeIdentidad.comun
#print axioms CodexBNivelesDeIdentidad.baja_uno
