import CodexBEntradasDeLosNiveles

/- Codex B · Si el nivel de salida no supera la entrada del
   siguiente padre hay un enlace con el destino protegido contra
   toda llegada antigua y contra la ventana de 16. -/
namespace CodexBEnlaceDeLosNiveles
open Salidas (T iterar)
open Reinicios (peso)
open CodexBArranque (Padre)
open CodexBNudoDeV (dentro)
open CodexBAjusteEnlace (Enlace)
open CodexBCincoPuertas (ancho)
open CodexBCruceVeintisiete (por construye)
open CodexBUltimoBrazo (V)
open CodexBOncePasosDeV (sirve)
open CodexBCincoNiveles (admite entrada serie bloqueo nivel elige fase especial huella recibida)
open CodexBSeparacionDeOnce (posible)
open CodexBDestinoDeLosNiveles (destino conserva)
open CodexBEntradasDeLosNiveles (ordena valores sin_previo)
open CodexBSufijosProtegidos (tabla todas k)
open CodexBPorSeiscientosTreintaYNueve (tramo)
open CodexBRestosDeEntrada (prefijo)
open CodexBDeCualquierPadreACualquiera (pasa)
open CodexBRedAmpliada (via)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
set_option maxHeartbeats 1500000
variable {r s y x q : ℕ}

theorem correcto (a : Padre r) (b : Padre s) :
    sirve (peso 16 r) (elige (peso 16 r) (s%9)) (V s%27) := by
  obtain ⟨l,u⟩ := ancho (dentro a 0)
  rw [show V s%27=3*(s%9)+1 by unfold V;omega]
  exact tabla l u (CodexBArranque.rasgo (CodexBPadresAltos.todas b)).2.1

theorem grande (h : por r s (elige (peso 16 r) (s%9)) y x) (w : peso 16 r≠11) :
    serie x=true := by
  obtain ⟨l,u⟩ := ancho h.1
  have p : 12≤peso 16 r := by omega
  have f := todas h.1.1 p (CodexBArranque.rasgo (CodexBPadresAltos.todas h.2.1.1)).2.1
  have d := (correcto h.1.1 h.2.1.1).2.1
  obtain ⟨j,t⟩ := h.2.2.1
  have e := ordena h t
  have a := prefijo h.1
  rw [t] at a
  generalize elige (peso 16 r) (s%9)=q at a e f d
  have g : j ≡ k (iterar 16 r%729) q [MOD 729] := by
    unfold k Nat.ModEq;omega
  have m : peso 11 q=18-peso 16 r := by omega
  obtain ⟨z,v⟩ := pow_dvd_pow 3 (by omega : 2≤18-peso 16 r)
  have c : V x ≡ iterar 11 q+3^(18-peso 16 r)*k (iterar 16 r%729) q [MOD 6561] := by
    rw [e,m,v,mul_comm (3^2),mul_assoc,mul_assoc z _ (k _ _)]
    exact ((g.mul_left' 9).mul_left z).add_left _
  rw [V,Nat.ModEq] at c
  unfold serie CodexBSufijosProtegidos.destino at f
  rwa [serie,show x%2187=((iterar 11 q+3^(18-peso 16 r)*k (iterar 16 r%729) q-1)/3)%2187 by omega]

theorem sexta (h : por r s 927 y x) :
    x%59049=huella (iterar 16 r%81) := by
  obtain ⟨j,t⟩ := h.2.2.1
  have e := ordena h t
  obtain ⟨_,_,_,⟨a,b⟩,_⟩ := valores
  rw [a,b,V] at e
  have l := prefijo h.1
  rw [t] at l
  unfold huella;omega

theorem once (h : por r s (elige 11 (s%9)) y x) (w : peso 16 r=11) (a : admite r s) :
    destino x := by
  by_cases d : s%9=6
  · rw [d,show elige 11 6=927 by decide] at h
    refine .inr (.inr ⟨iterar 16 r%81,Nat.mod_lt _ (by decide),?_,sexta h,?_⟩)
    · rw [CodexBCincoNiveles.once,Nat.mod_mod]
      exact posible h.1.1 w
    rw [fase]
    rw [admite,bloqueo,ite_eq_left w] at a
    exact (recibida h.2.1 d (CodexBCincoNiveles.cota _)).mp a
  apply Or.inr
  apply Or.inl
  obtain ⟨j,t⟩ := h.2.2.1
  have e := ordena h t
  have l := prefijo h.1
  rw [t] at l
  have g := List.all_eq_true.mp CodexBUnaExcepcionTernaria.antigua _ h.1.1
  simp only [CodexBUnaExcepcionTernaria.prueba,Bool.and_eq_true,decide_eq_true_eq] at g
  have v := g.1 w
  obtain ⟨⟨k0,v0⟩,⟨k1,v1⟩,⟨k3,v3⟩,_,⟨k7,v7⟩,_⟩ := valores
  unfold especial CodexBCincoNiveles.resto
  rcases (CodexBArranque.rasgo (CodexBPadresAltos.todas h.2.1.1)).2.1 with b|b|b|b|b
  · rw [b,show elige 11 0=303 by decide,k0,v0,V] at e
    rw [b,show elige 11 0=303 by decide] at l;omega
  · rw [b,show elige 11 1=1823 by decide,k1,v1,V] at e
    rw [b,show elige 11 1=1823 by decide] at l;omega
  · rw [b,show elige 11 3=235 by decide,k3,v3,V] at e
    rw [b,show elige 11 3=235 by decide] at l;omega
  · contradiction
  rw [b,show elige 11 7=297 by decide,k7,v7,V] at e
  rw [b,show elige 11 7=297 by decide] at l;omega

theorem suficiente (a : Padre r) (b : Padre s) (g : admite r s) :
    Enlace r s 27 17 tramo := by
  have f := correcto a b
  obtain ⟨u,m,v,l,p⟩ := construye a b f
  refine ⟨u,m,v,l,fun n=>?_⟩
  have h := p n
  have c : destino (CodexBArranque.P s (v+3^17*n)) := by
    by_cases w : peso 16 r=11
    · rw [w] at h
      exact once h w g
    exact Or.inl (grande h w)
  exact ⟨pasa h f,sin_previo h c (grande h),conserva (via h.2.1) c⟩

end CodexBEnlaceDeLosNiveles
#print axioms CodexBEnlaceDeLosNiveles.grande
#print axioms CodexBEnlaceDeLosNiveles.sexta
#print axioms CodexBEnlaceDeLosNiveles.suficiente
