import CodexBIgualdadDeFilas

/- Codex B · Una pregunta sobre cualquier vector firmado se puede
   expresar como igualdad de dos filas dentro de una sola subfamilia.
   Las dos funciones de copia se fijan antes de elegir los viajeros. -/
namespace CodexBTrasladarUnaCasilla
open Salidas (T iterar sumar)
open Reinicios (peso)
open CodexBEncuentroDieciseis (viajero)
open CodexBCartografia
open CodexBIgualdadDeFilas (coincide mismaFila cero)
open CodexBAlcanzaCadaViajero (clase)
open CodexBCopiaSimultanea (D)
open CodexBCincoFechasDeAjuste (reducido)
open CodexBCopiasDeTodosLosPadres (lista replica todos orden)
open CodexBVentanaTernaria (largo)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y w v i j a b h P Q : ℕ} {u : Coordenadas}
set_option maxHeartbeats 1450000

theorem cambio (p : viajero w) (q : viajero v)
    (f : iterar i x=T w ∧ peso i x=P) (g : iterar j y=T v ∧ peso j y=Q)
    (e : u=((j:ℤ)-i,(Q:ℤ)-P)) : coincide x y ↔ pista w v u := by
  rw [CodexBCuartoPiso.cola (CodexBCuartoPiso.uno p) (CodexBCuartoPiso.uno q),e]
  constructor
  · rintro ⟨m,r,t⟩
    have c := estira (show anota x m y m 0 from
      ⟨r,by unfold marca;rw [t,sub_self]⟩) (i+j)
    obtain ⟨k,l⟩ := c
    have s : m+(i+j) = i+(m+j) := by omega
    have a : m+(i+j)=j+(m+i) := by omega
    have r₁ := congrArg Prod.snd l
    simp only [Prod.snd_sub,marca,Prod.snd_zero] at r₁
    have u₁ : peso (i+(m+j)) x=peso (j+(m+i)) y := by rw [←s,←a];omega
    have u₂ : iterar (i+(m+j)) x = iterar (j+(m+i)) y := by rw [←s,←a,k]
    rw [Cota.sumaPeso i _ x,Cota.sumaPeso j _ y,f.1,g.1,f.2,g.2] at u₁
    rw [sumar i _ x,sumar j _ y,f.1,g.1] at u₂
    exact ⟨_,_,u₂,by ext <;> simp only [Prod.fst_sub,Prod.snd_sub,marca] <;> omega⟩
  rintro ⟨c,d,t,l⟩
  have r₁ := congrArg Prod.fst l
  have r₂ := congrArg Prod.snd l
  simp only [marca,Prod.fst_sub,Prod.snd_sub] at r₁ r₂
  apply cero.mp
  refine ⟨i+c,j+d,by rw [sumar,sumar,f.1,g.1,t],?_⟩
  rw [sub_eq_zero]
  unfold marca
  rw [Cota.sumaPeso,Cota.sumaPeso,f.1,g.1,f.2,g.2]
  ext <;> simp only <;> omega

def Copia (a b h : ℕ) (R : ℕ → ℕ) :=
    (∀ w, viajero w → R w∈clase a b h ∧ viajero (R w)) ∧
    (∀ w v, viajero w → viajero v → w<v → R w<R v)

theorem esCopia {m L : ℕ} (r : lista a b h m P L) :
    Copia a b h (replica a b h m P L) :=
  ⟨fun _ p=>⟨(todos r p).1,(todos r p).2.1⟩,fun _ _ p q=>orden r p q⟩

theorem lectura (s : viajero a) (r : reducido a b h) (u : Coordenadas) :
    ∃ X Y : ℕ → ℕ, Copia a b h X ∧ Copia a b h Y ∧
      ∀ w v, viajero w → viajero v →
        (mapa (ventana 45) w v u ↔ mismaFila (X w) (Y v)) := by
  let P := D b+(-u.2).toNat
  let Q := D b+u.2.toNat
  let m := max P Q-11
  let base := max (largo (P+(h+2))) (largo (Q+(h+2)))
  let L := base+(-u.1).toNat
  let M := base+u.1.toNat
  have d : lista a b h m P L :=
    ⟨s,r,Nat.le_add_right _ _,by unfold m;omega,by unfold L base;omega⟩
  have f : lista a b h m Q M :=
    ⟨s,r,Nat.le_add_right _ _,by unfold m;omega,by unfold M base;omega⟩
  refine ⟨_,_,esCopia d,esCopia f,?_⟩
  intro w v p q
  obtain ⟨_,g,A⟩ := todos d p
  obtain ⟨_,k,B⟩ := todos f q
  rw [CodexBCoordenadasEn45.completa p q le_rfl,CodexBIgualdadDeFilas.exacta g k]
  apply (cambio p q A B ?_).symm
  ext <;> simp only
  · unfold L M;omega
  · unfold P Q;omega

end CodexBTrasladarUnaCasilla
#print axioms CodexBTrasladarUnaCasilla.cambio
#print axioms CodexBTrasladarUnaCasilla.esCopia
#print axioms CodexBTrasladarUnaCasilla.lectura
