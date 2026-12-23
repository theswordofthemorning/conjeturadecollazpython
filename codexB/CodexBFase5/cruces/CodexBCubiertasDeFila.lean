import CodexBCuentaEnUnaVuelta

/- Codex B · Los extremos iniciales son disjuntos y los finales
   también, incluso al reunir todas las clases de origen. -/
namespace CodexBCubiertasDeFila
open CodexBArranque CodexBTextoDeUves CodexBInventarioDePesos
open CodexBPalabrasDeRed CodexBPalabrasReales CodexBFilasPorClase
open CodexBDosRestosDeFila CodexBRegresaPorUves
open CodexBCuentaEnUnaVuelta (conjunto por_padre)
open CodexBFilasDeLectura (total)
open CodexBNudoDeV (En)
open CodexBRutaAbierta (Ruta)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
  padres extra palabras filas
variable {i j r s n k x y z : ℕ} {L K : List Pieza} {a : ℕ → Bool} {m b : Fila}

theorem datos (h : (r,L)∈filas a n i) : Padre r ∧ r%9=i ∧ L∈palabras a n r := by
  obtain ⟨g,f⟩ := pertenece.mp h
  exact ⟨(clase.mp g).1,(clase.mp g).2,f⟩

theorem unica_ida (p : m∈filas a n i) (q : b∈filas a n j) (h : sale m x) (g : sale b x) :
    i=j ∧ m=b := by
  obtain ⟨r,L⟩ := m
  obtain ⟨s,K⟩ := b
  obtain ⟨u,f,t⟩ := datos p
  obtain ⟨v,k,w⟩ := datos q
  obtain ⟨y,l,e⟩ := h
  obtain ⟨z,l',e'⟩ := g
  have a0 : r=s := l.2.symm.trans l'.2
  subst s
  have h1 := (no_repite_origen u t w e e').1
  exact ⟨f.symm.trans k,by rw [h1]⟩

theorem unica_vuelta (p : m∈filas a n i) (q : b∈filas a n j) (h : llega m z)
    (g : llega b z) : i=j ∧ m=b := by
  obtain ⟨r,L⟩ := m
  obtain ⟨s,K⟩ := b
  obtain ⟨u,f,t⟩ := datos p
  obtain ⟨v,k,w⟩ := datos q
  obtain ⟨x,l,e⟩ := h
  obtain ⟨y,l',e'⟩ := g
  obtain ⟨c,d,_⟩ := existe u t
  obtain ⟨c',d',_⟩ := existe v w
  have h1 : vuelve L.reverse z x := by rw [vuelve,List.reverse_reverse];exact e
  have h2 : vuelve K.reverse z y := by rw [vuelve,List.reverse_reverse];exact e'
  obtain ⟨a0,e0⟩ := CodexBExtremosUnicos.retrocede (fun d p=>c d (List.mem_reverse.mp p))
    (fun d p=>c' d (List.mem_reverse.mp p)) (by rw [al_reves,al_reves,d,d']) h1 h2
  subst y
  have a1 : r=s := l.2.symm.trans l'.2
  have a2 : L=K := by simpa only [List.reverse_reverse] using congrArg List.reverse a0
  subst s K
  exact ⟨f.symm.trans k,rfl⟩

theorem origen (h : m∈filas a n i) (k : ℕ) :
    (conjunto (sale m) (589824*(2^(14*n)*k))).card=k := by
  obtain ⟨r,L⟩ := m
  obtain ⟨s,_,u,l,v,_,e⟩ := lineal h
  apply por_padre (datos h).1 l
  intro x
  simp only [sale,e]
  exact ⟨fun ⟨_,j,a0,_⟩=>⟨j,a0⟩,fun ⟨j,a0⟩=>⟨_,j,a0,rfl⟩⟩

theorem destino (h : m∈filas a n i) (k : ℕ) :
    (conjunto (llega m) (589824*(3^(total m.2)*k))).card=k := by
  obtain ⟨r,L⟩ := m
  obtain ⟨s,p,u,_,v,l,e⟩ := lineal h
  apply por_padre p l
  intro y
  simp only [llega,e]
  exact ⟨fun ⟨_,j,_,a0⟩=>⟨j,a0⟩,fun ⟨j,a0⟩=>⟨_,j,rfl,a0⟩⟩

def viaje (i n x y : ℕ) := ∃ r, En r x ∧ r%9=i ∧ Ruta x y n

theorem lectura : viaje i n x y ↔ ∃ m∈filas toda n i, relacion m x y := by
  constructor
  · rintro ⟨r,p,g,L,c,d,e⟩
    refine ⟨(r,L),pertenece.mpr ⟨clase.mpr ⟨p.1,g⟩,?_⟩,p,e⟩
    rw [←d]
    exact recobra p c e rfl
  rintro ⟨⟨r,L⟩,h,p,e⟩
  obtain ⟨u,j,f⟩ := datos h
  obtain ⟨c,d,_⟩ := existe u f
  exact ⟨r,p,j,L,c,d,e⟩

end CodexBCubiertasDeFila
#print axioms CodexBCubiertasDeFila.unica_ida
#print axioms CodexBCubiertasDeFila.unica_vuelta
#print axioms CodexBCubiertasDeFila.origen
#print axioms CodexBCubiertasDeFila.destino
#print axioms CodexBCubiertasDeFila.lectura
