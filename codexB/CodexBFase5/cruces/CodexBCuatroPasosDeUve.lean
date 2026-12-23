import CodexBDosDibujosDeAscenso

/- Codex B · R196. Tabla de subida de cuatro enlaces. Desde
   cualquier mínimo de una cola por encima de dos, la marca
   es visible exactamente en la siguiente V. -/
namespace CodexBCuatroPasosDeUve
open CodexBTodasLasUniones (Sitio)
open CodexBCincoLetras (Letra lee tipo inicio fin)
open CodexBOchoFilas (U origen avanza concreta)
open CodexBRetornoDeLetras (sitio)
open CodexBDosDibujosDeAscenso (marca puntos)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y z t : ℕ}
set_option maxHeartbeats 2000000

def Activa (x : ℕ) := lee x=.A ∨ lee x=.D
def Baja (x : ℕ) := lee x=.B ∨ lee x=.C
def Ocho (x : ℕ) := lee x=.D ∨ lee x=.E
def Dos (x : ℕ) := lee x=.A ∨ Baja x

theorem local_ (p : Sitio x) :
    (Activa x ∧ Ocho (U x) ∧ 2*U x=3*x+1) ∨
    (Activa x ∧ Dos (U x) ∧ 4*U x=3*x+2) ∨
    (Baja x ∧ 8*U x≤3*x+4) ∨ (lee x=.E ∧ 4*U x=x) := by
  obtain ⟨f,n,rfl⟩ := (show ∃ f n, x = inicio f n from ⟨_,_,origen p⟩)
  rw [(avanza f n).1]
  have r : ∀ a, tipo a=8 → a=.D ∨ a=.E := by decide +kernel
  have u : ∀ a, tipo a=2 → a=.A ∨ a=.B ∨ a=.C := by decide +kernel
  have h : tipo (lee (fin f n))=(CodexBCincoLetras.tabla f).fin :=
    (CodexBCincoLetras.de_sitio (CodexBOchoFilas.modulos f n).2).trans
      (CodexBOchoFilas.modulos f n).1
  unfold Activa Ocho Dos Baja
  rw [(concreta f n).2.1]
  cases f
  · exact .inr (.inl ⟨.inl rfl,u _ h,by simp [inicio,fin,CodexBCincoLetras.tabla];omega⟩)
  · exact .inl ⟨.inl rfl,r _ h,by simp [inicio,fin,CodexBCincoLetras.tabla];omega⟩
  · exact .inr (.inr (.inl ⟨.inl rfl,by simp [inicio,fin,CodexBCincoLetras.tabla];omega⟩))
  · exact .inr (.inr (.inl ⟨.inr rfl,by simp [inicio,fin,CodexBCincoLetras.tabla];omega⟩))
  · exact .inr (.inr (.inl ⟨.inr rfl,by simp [inicio,fin,CodexBCincoLetras.tabla];omega⟩))
  · exact .inr (.inl ⟨.inr rfl,u _ h,by simp [inicio,fin,CodexBCincoLetras.tabla];omega⟩)
  · exact .inl ⟨.inr rfl,r _ h,by simp [inicio,fin,CodexBCincoLetras.tabla];omega⟩
  exact .inr (.inr (.inr ⟨rfl,by simp [inicio,fin,CodexBCincoLetras.tabla];omega⟩))

theorem maximo (p : Sitio x) : 2*U x≤3*x+1 := by
  rcases local_ p with ⟨_,_,t⟩|⟨_,_,t⟩|⟨_,t⟩|⟨_,t⟩ <;> omega

theorem activa (p : Sitio x) (a : Activa x) :
    (Ocho (U x) ∧ 2*U x=3*x+1) ∨ (Dos (U x) ∧ 4*U x=3*x+2) := by
  rcases local_ p with ⟨_,g⟩|⟨_,g⟩|⟨b,_⟩|⟨e,_⟩
  · exact .inl g
  · exact .inr g
  · rcases a with h|h <;> rcases b with j|j <;> simp [h] at j
  rcases a with h|h <;> simp [h] at e

theorem inicio_alto (p : Sitio x) (a : 2<x) (b : x≤U x) (c : x≤U (U x)) :
    Activa x ∧ lee (U x)=.D ∧ 2*U x=3*x+1 := by
  rcases local_ p with ⟨u,h,t⟩|⟨_,_,t⟩|⟨_,t⟩|⟨_,t⟩
  · rcases h with v|v
    · exact ⟨u,v,t⟩
    have g := local_ (sitio p)
    simp [Activa,Baja,v] at g
    omega
  all_goals omega

theorem dos_mas (p : Sitio x) (q : 8≤y) (a : Activa x) (b : 8*x≤18*y+10)
    (g : y≤U (U x)) : Activa (U x) := by
  by_contra h
  have t := maximo p
  rcases local_ (sitio p) with ⟨r,_⟩|⟨r,_⟩|⟨r,v⟩|⟨_,v⟩
  · exact h r
  · exact h r
  · rcases activa p a with ⟨u,_⟩|⟨_,l⟩
    · rcases u with e|e <;> rcases r with j|j <;> simp [e] at j
    omega
  omega

def Cuatro (x : ℕ) := x≤U x ∧ x≤U (U x) ∧ x≤U (U (U x)) ∧ x≤U (U (U (U x)))
def Patron (x : ℕ) := Activa x ∧ lee (U x)=.D ∧
  ((lee (U (U x))=.D ∧ Activa (U (U (U x)))) ∨
   (lee (U (U x))=.A ∧ lee (U (U (U x)))=.D))

theorem necesaria (p : Sitio x) (a : 2<x) (g : Cuatro x) : Patron x := by
  have q : 8≤x := by unfold Sitio at p;omega
  obtain ⟨b,c,t⟩ := inicio_alto p a g.1 g.2.1
  have u := sitio p
  have e := dos_mas u q (.inr c) (by omega) g.2.2.1
  have r := maximo u
  have f := dos_mas (sitio u) q e (by omega) g.2.2.2
  refine ⟨b,c,?_⟩
  rcases e with j|j
  · right
    refine ⟨j,?_⟩
    rcases f with k|k
    · have l := g.2.2.1
      rcases activa u (.inr c) with ⟨d,_⟩|⟨_,m⟩
      · rcases d with w|w <;> simp [j] at w
      rcases activa (sitio u) (.inl j) with ⟨d,_⟩|⟨_,n⟩
      · rcases d with w|w <;> simp [k] at w
      omega
    exact k
  exact .inl ⟨j,f⟩

theorem marca_siguiente (p : Sitio x) (a : 2<x) (g : Cuatro x) : 0<marca (U x) := by
  obtain ⟨_,b,⟨e,_⟩|⟨e,f⟩⟩ := necesaria p a g <;> simp_all only [marca,puntos] <;> simp_all

end CodexBCuatroPasosDeUve
#print axioms CodexBCuatroPasosDeUve.local_
#print axioms CodexBCuatroPasosDeUve.necesaria
#print axioms CodexBCuatroPasosDeUve.marca_siguiente
