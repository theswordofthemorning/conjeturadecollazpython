import CodexBCopiaSimultanea
import CodexBCoordenadasEn45

/- Codex B · Candidato al cuarto piso de la igualdad identitaria de Omar.
   El conjunto completo de coordenadas se conserva en ambos sentidos.
   Una cadena de la copia puede pasar por viajeros ajenos a la copia. -/
namespace CodexBCuartoPiso
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero en)
open CodexBCopiaSimultanea
open CodexBCartografia
open CodexBCoordenadasEn45 (completa dieciocho)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {a b h L w v x y i j N P : ℕ} {u : Coordenadas}
set_option maxHeartbeats 1500000

theorem uno (p : viajero w) : iterar 1 w=T w ∧ peso 1 w=1 := by
  have f := CodexBNudoDeV.cuatro (en p)
  rw [iterar,iterar,peso,peso,show w%2=1 by omega]
  exact ⟨rfl,rfl⟩

theorem despues (f : iterar N x=T w ∧ peso N x=P)
    (g : iterar N y=T v ∧ peso N y=P) :
    anota x (i+N) y (j+N) u ↔ anota (T w) i (T v) j u := by
  have e : marca x N=marca y N := by unfold marca;rw [f.2,g.2]
  unfold anota
  rw [Nat.add_comm i N,Nat.add_comm j N,sumar,sumar,suma,suma,e,f.1,g.1,
    add_sub_add_left_eq_sub]

theorem cola (f : iterar N x=T w ∧ peso N x=P)
    (g : iterar N y=T v ∧ peso N y=P) :
    pista x y u ↔ pista (T w) (T v) u := by
  constructor
  · rintro ⟨i,j,e⟩
    exact ⟨i,j,(despues f g).mp (estira e N)⟩
  rintro ⟨i,j,e⟩
  exact ⟨_,_,(despues f g).mpr e⟩

theorem traslada (c : apto a b h L) (p : viajero w) (q : viajero v) :
    anota (copia a b h L w) (i+(D b+L)) (copia a b h L v) (j+(D b+L)) u ↔
    anota w (i+1) v (j+1) u :=
  (despues (sincroniza c p) (sincroniza c q)).trans (despues (uno p) (uno q)).symm

theorem coordenadas (c : apto a b h L) (p : viajero w) (q : viajero v) :
    pista (copia a b h L w) (copia a b h L v) u ↔ pista w v u :=
  (cola (sincroniza c p) (sincroniza c q)).trans (cola (uno p) (uno q)).symm

theorem cuarto (r : viajero a) (c : apto a b h L) (p : viajero w) (q : viajero v) :
    mapa (ventana 45) (copia a b h L w) (copia a b h L v) u ↔
    mapa (ventana 45) w v u :=
  (completa (dentro r b h L w).2 (dentro r b h L v).2 le_rfl).trans
    ((coordenadas c p q).trans (completa p q le_rfl).symm)

theorem reducida (r : viajero a) (c : apto a b h L) (p : viajero w) (q : viajero v) :
    mapa CodexBBastanDieciocho.red (copia a b h L w) (copia a b h L v) u ↔
    mapa CodexBBastanDieciocho.red w v u :=
  (dieciocho (dentro r b h L w).2 (dentro r b h L v).2).trans
    ((coordenadas c p q).trans (dieciocho p q).symm)

theorem posicion (c : apto a b h L) (p : viajero w) :
    anota (copia a b h L w) (D b+L) w 1
      ((D b+L:ℕ)- (1:ℤ), (peso (D b) a : ℤ)) := by
  obtain ⟨f,g⟩ := sincroniza c p
  refine ⟨f.trans (uno p).1.symm,?_⟩
  ext <;> simp [marca,g,(uno p).2]

end CodexBCuartoPiso
#print axioms CodexBCuartoPiso.uno
#print axioms CodexBCuartoPiso.despues
#print axioms CodexBCuartoPiso.cola
#print axioms CodexBCuartoPiso.traslada
#print axioms CodexBCuartoPiso.coordenadas
#print axioms CodexBCuartoPiso.cuarto
#print axioms CodexBCuartoPiso.reducida
#print axioms CodexBCuartoPiso.posicion
