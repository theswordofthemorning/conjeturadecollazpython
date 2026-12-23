import CodexBInversionEnFilaCero

/- Codex B · La triangulación por la rama central conserva una
   traza completa en ambas realizaciones, hasta cada fecha propia.
   Sólo se usan los contactos y pesos de las aristas presentes. -/
namespace CodexBTriangulaDosMapas
open Salidas (iterar)
open Reinicios (peso)
open CodexBCartografia (Coordenadas Ruta anota marca ventana triangula inversa)
open CodexBOrdenDeLaBola (Hilo Lectura)
open CodexBBolaDeLaCarta (Vista Bola)
open CodexBComparacionDeRutas (valor mide suma)
open CodexBPuntosDeLaCarta (unica)
open CodexBBitsDeLaRed (entero)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x y X Y z Z i j k l R n : ℕ} {u v : Coordenadas} {F : ℕ → ℕ → Prop}
set_option maxHeartbeats 1900000

def Prefijo (i x X : ℕ) := ∀ s ≤ i, peso s x=peso s X
def Pareja (x X y Y : ℕ) (u : Coordenadas) := ∃ i j, anota x i y j u ∧ anota X i Y j u ∧ Prefijo i x X ∧ Prefijo j y Y

theorem extiende (g : iterar i x = iterar j y) (G : iterar i X = iterar j Y)
    (p : Prefijo i x X) (r : Prefijo j y Y) (q : Prefijo k y Y) :
    Prefijo (i+(k-j)) x X := by
  intro s t
  by_cases l : s ≤ i
  · exact p s l
  have a := q (j+(s-i)) (by omega)
  rw [Cota.sumaPeso,Cota.sumaPeso,r j le_rfl,←g,←G] at a
  rw [show s = i+(s-i) by omega,Cota.sumaPeso,Cota.sumaPeso,p i le_rfl]
  omega

theorem cruza (p : Pareja x X y Y u) (q : Pareja y Y z Z v) :
    Pareja x X z Z (u+v) := by
  obtain ⟨i,j,c,C,a,b⟩ := p
  obtain ⟨k,l,d,D,e,f⟩ := q
  exact ⟨_,_,triangula c d,triangula C D,extiende c.1 C.1 a b e,
    extiende d.1.symm D.1.symm f e b⟩

theorem gira (p : Pareja x X y Y u) : Pareja y Y x X (-u) := by
  obtain ⟨i,j,g,G,a,b⟩ := p
  exact ⟨j,i,inversa g,inversa G,b,a⟩

theorem fija (p : Pareja x X y Y u) (g : x=X) : y=Y := by
  obtain ⟨i,j,c,C,_,b⟩ := p
  exact unica (entero b) (by rw [←c.1,g,C.1])

theorem arista (g : Vista R z Z F) (p : F x X) (q : F y Y)
    (e : CodexBCartografia.enlace (ventana 45) x y u) : Pareja x X y Y u := by
  obtain ⟨_,_,i,j,h,f,c⟩ := e
  exact ⟨i,j,c,(g.cita p q i h j f u).mp c,
    fun k l=>g.pesos p k (l.trans h),fun k l=>g.pesos q k (l.trans f)⟩

theorem viaja (g : Vista R z Z F) (p : F x X) (l : n≤R)
    (r : Ruta (ventana 45) x z n u) : Pareja x X z Z u := by
  induction r generalizing X with
  | cero a =>
    have t : X=Z := le_antisymm ((g.orden p g.centro).mp le_rfl)
      ((g.orden g.centro p).mp le_rfl)
    subst X
    exact ⟨0,0,⟨rfl,sub_self _⟩,⟨rfl,sub_self _⟩,
      fun i l=>g.pesos g.centro i (by omega),fun i l=>g.pesos g.centro i (by omega)⟩
  | @paso a b c m f h e r ih =>
    obtain ⟨B,q⟩ := (g.izquierda b).mp ⟨_,by omega,_,r⟩
    exact cruza (arista g p q e) (ih g q (by omega))

theorem lectura (g : Vista R z Z F) (p : F x X) (e : Lectura R z x u) :
    Pareja x X z Z u := by
  rcases e with ⟨m,l,t⟩|⟨_,y,v,w,a,⟨m,l,t⟩,rfl⟩
  · exact viaja g p l t
  obtain ⟨Y,q⟩ := (g.izquierda y).mp ⟨m,l,w,t⟩
  exact cruza (arista g p q a) (viaja g q l t)

theorem identifica (a : Pareja x X z Z u) (b : Pareja y Y z Z v)
    (t : x≤y) (T : X≤Y) (h : valor v<valor u) : x=X ∧ y=Y ∧ z=Z := by
  obtain ⟨i,j,e,E,p,q⟩ := cruza a (gira b)
  have n : valor (-v) = -valor v := by
    have f := suma v (-v)
    rw [add_neg_cancel,show valor 0=0 by simp [valor]] at f
    linarith
  have d := mide e
  rw [suma,n] at d
  obtain ⟨s,t⟩ := CodexBInversionEnFilaCero.identifica e.1 E.1
    (by linarith only [d,h]) t T p q
  exact ⟨s,t,fija a s⟩

end CodexBTriangulaDosMapas
#print axioms CodexBTriangulaDosMapas.extiende
#print axioms CodexBTriangulaDosMapas.cruza
#print axioms CodexBTriangulaDosMapas.lectura
#print axioms CodexBTriangulaDosMapas.identifica
