import CodexBCoordenadaDeUnaUve
import CodexBTodasLasRutas
import CodexBReglasDeDecision

/- Codex B · El dibujo se lee en coordenadas racionales. Guarda
   cada vértice con su observación, las posiciones de los extremos,
   todas las listas de piezas y el lugar del viajero consultado. -/
namespace CodexBLaRedComoDato
open CodexBTextoDeUves CodexBRedDeOmar CodexBCoordenadaDeUnaUve
open CodexBRegistroDeUnaRuta CodexBTodasLasRutas CodexBDatosPeriodicos
open Sentido
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {α : Type} {f : ℕ → α} {x y z : ℕ} {a : α} {p q : ℚ} {L K : List Pieza}

abbrev Dibujo (α : Type) := ℚ → α → List Pieza → ℚ → Prop

def red (f : ℕ → α) (x : ℕ) : Dibujo α :=
  fun p a L q=>∃ y z, ubica x y p ∧ f y=a ∧ lee L y z ∧ ubica x z q

theorem vertice : red f x p a [] p ↔ ∃ y, ubica x y p ∧ f y=a := by
  constructor
  · rintro ⟨y,_,u,v,_⟩
    exact ⟨y,u,v⟩
  rintro ⟨y,u,v⟩
  exact ⟨y,y,u,v,rfl,u⟩

theorem todos : Misma x y ↔ ∃ p, ubica x y p ∧ red f x p (f y) [] p := by
  rw [existe]
  exact ⟨fun ⟨p,h⟩=>⟨p,h,vertice.mpr ⟨y,h,rfl⟩⟩,fun ⟨p,h,_⟩=>⟨p,h⟩⟩

theorem lectura (u : ubica x y p) (v : ubica x z q) :
    red f x p a L q ↔ f y=a ∧ lee L y z := by
  refine ⟨?_,fun ⟨b,h⟩=>⟨y,z,u,b,h,v⟩⟩
  rintro ⟨w,t,m,b,h,j⟩
  rwa [((igual u m).mpr rfl),((igual v j).mpr rfl),and_iff_right b]

theorem centro : red f x 1 a [] 1 ↔ f x=a := by
  rw [lectura (raiz x) (raiz x),lee,and_iff_left rfl]

theorem minimo (f : ℕ → α) :
    Minima x ↔ ∀ p a, red f x p a [] p → 1≤p := by
  constructor
  · intro h p a r
    obtain ⟨y,u,_⟩ := vertice.mp r
    exact le_of_not_gt (fun t=>((orden u (raiz x)).mpr t).not_ge (h _ (existe.mpr ⟨_,u⟩)))
  intro h y b
  obtain ⟨p,u,r⟩ := (todos (f:=f)).mp b
  exact le_of_not_gt (fun t=>((orden u (raiz x)).mp t).not_ge (h _ _ r))

def anota (f : ℕ → α) (x : ℕ) : α × Registro α := (f x,todas directo f x)
def lee_dibujo (u : Registro (Registro (α × Registro α))) : Dibujo α :=
  fun p a L q=>∃ A K v W b,
    u A v ∧ v K (a,W) ∧ W L b ∧ p=escala K/escala A ∧ q=p/escala L

theorem dibuja (f : ℕ → α) :
    red f=(fun x=>lee_dibujo (todas directo (todas inverso (anota f)) x)) := by
  funext x p a L q
  apply propext
  constructor
  · rintro ⟨y,z,u,b,h,v⟩
    have t := (igual v (avanza u h)).mp rfl
    obtain ⟨w,A,K,r,s,e⟩ := u
    exact ⟨A,K,_,todas directo f y,f z,⟨w,r,rfl⟩,
      ⟨y,s,Prod.ext b rfl⟩,⟨z,h,rfl⟩,e,t⟩
  rintro ⟨A,K,v,W,b,⟨w,r,rfl⟩,⟨y,s,j⟩,o,e,t⟩
  have l : f y=a := congrArg Prod.fst j
  have k : todas directo f y=W := congrArg Prod.snd j
  rw [←k] at o
  obtain ⟨z,h,_⟩ := o
  have u : ubica x y p := ⟨w,A,K,r,s,e⟩
  exact ⟨y,z,u,l,h,by rw [t];exact avanza u h⟩

theorem entera (h : Aproximable f) : Aproximable (red f) := by
  have b : Aproximable (anota f) := dos h (completa h directo) Prod.mk
  rw [dibuja]
  exact aplica (completa (completa b inverso) directo) lee_dibujo

end CodexBLaRedComoDato

#print axioms CodexBLaRedComoDato.todos
#print axioms CodexBLaRedComoDato.lectura
#print axioms CodexBLaRedComoDato.centro
#print axioms CodexBLaRedComoDato.minimo
#print axioms CodexBLaRedComoDato.dibuja
#print axioms CodexBLaRedComoDato.entera
