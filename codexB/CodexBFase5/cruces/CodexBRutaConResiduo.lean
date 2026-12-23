import CodexBPerfilDeUnGrupo
import CodexBReservaCaja

/- Codex B · Consultar una posición de la red y el resto del viajero
   encontrado. Se conservan todas las escrituras de la misma duración. -/
namespace CodexBRutaConResiduo
open CodexBTextoDeUves CodexBVentanaDeRutas CodexBFilasPorClase
open CodexBFilasDeLectura (tramo total cadena)
open CodexBRutaAbierta (abre)
open CodexBCambioDeBase (altura)
open CodexBUltimoBrazo (V)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes filas
variable {x y u v m n : ℕ} {L K : List Pieza}

theorem sale (g : x ≡ u [MOD ancho (largo L)]) (e : lee L x y) : ∃ v, lee L u v := by
  by_cases a : L=[]
  · subst L;exact ⟨u,rfl⟩
  have p := ((cadena a e).padres e).1
  have f : (x%589824,lista L)∈filas toda (largo L) (x%589824%9) := by
    apply pertenece.mpr
    refine ⟨CodexBInventarioDePesos.clase.mpr ⟨p.1,rfl⟩,?_⟩
    have b := CodexBPalabrasReales.recobra (a:=toda) p (CodexBLecturaUnica.completa L)
      ((conserva _ _ _).mpr e) rfl
    rwa [CodexBLecturaUnica.suma] at b
  obtain ⟨v,_,b⟩ := (salida_fija f g).mp ⟨y,p,(conserva _ _ _).mpr e⟩
  exact ⟨v,(conserva _ _ _).mp b⟩

theorem saldo (e : lee L x y) (g : lee L u v) :
    3^total L*x+2^(14*largo L)*v=3^total L*u+2^(14*largo L)*y := by
  by_cases a : L=[]
  · subst L
    rw [lee] at e g
    simp [total,largo,e,g,add_comm]
  exact (cadena a e).saldo e g

theorem ida (g : x ≡ u [MOD ancho (largo L)*m]) (e : lee L x y) :
    ∃ v, lee L u v ∧ y ≡ v [MOD m] := by
  obtain ⟨v,f⟩ := sale (g.of_dvd (dvd_mul_right _ _)) e
  have p : x ≡ u [MOD 2^(14*largo L)*m] := g.of_dvd
    (Nat.mul_dvd_mul (dvd_mul_left _ 589824) (dvd_refl m))
  have s := saldo e f
  refine ⟨v,f,Nat.ModEq.symm (Nat.ModEq.mul_left_cancel' (by positivity : 2^(14*largo L)≠0)
    (Nat.ModEq.add_left_cancel (p.mul_left (3^total L)) ?_))⟩
  rw [s]

theorem vuelta (g : y ≡ v [MOD alto (largo L)*m]) (e : lee L x y) :
    ∃ u, lee L u v ∧ x ≡ u [MOD m] := by
  obtain ⟨u,f⟩ := CodexBPerfilDeUnGrupo.traslada (g.of_dvd (dvd_mul_right _ _)) e
  have t : total L≤altura (largo L) := by
    have := CodexBCambioDeBase.ancho e
    unfold altura
    omega
  have p : y ≡ v [MOD 3^total L*m] := g.of_dvd
    (Nat.mul_dvd_mul (dvd_mul_of_dvd_right (pow_dvd_pow _ t) 589824) (dvd_refl m))
  refine ⟨u,f,Nat.ModEq.mul_left_cancel' (by positivity : 3^total L≠0)
    (Nat.ModEq.add_right_cancel (p.symm.mul_left (2^(14*largo L))) ?_)⟩
  rw [saldo e f]

theorem tamano (e : lee L x y) : y≤2^(14*largo L)*x := by
  induction L generalizing x with
  | nil => rw [lee] at e;simp [largo,e]
  | cons d L ih =>
    obtain ⟨z,p,q⟩ : ∃ z, enlace d x z ∧ lee L z y := e
    have h : Salidas.iterar (14*paso d) x=V z := by
      cases d with
      | una r s => rw [enlace] at p;exact p.2.2
      | dos r s => rw [enlace] at p;exact p.2.2.2
    have b := CodexBReservaCaja.cota x (14*paso d)
    rw [h,V] at b
    rw [largo,mul_add,pow_add,mul_comm (2^(14*paso d)),mul_assoc]
    exact (ih q).trans (Nat.mul_le_mul_left _ (by omega))

end CodexBRutaConResiduo
#print axioms CodexBRutaConResiduo.sale
#print axioms CodexBRutaConResiduo.ida
#print axioms CodexBRutaConResiduo.vuelta
#print axioms CodexBRutaConResiduo.tamano
