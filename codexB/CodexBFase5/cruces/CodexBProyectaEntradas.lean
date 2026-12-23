import CodexBClavesDeEntrada

/- Codex B · La proyección a nueve tritos de cualquier entrada
   pertenece a una tabla pequeña. Las siete claves elegidas
   aparecen en todos los padres. -/
namespace CodexBProyectaEntradas
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBCuentaCatorce
open CodexBSelloDeEntrada CodexBClavesDeEntrada CodexBPrevioDeV
open CodexBCorteCatorce (Envia tritos)
open CodexBNudoDeV (En dentro)
open CodexBNudoCorto CodexBDosExcepciones
open CodexBTextoDeUves (enlace)
open CodexBCincoCopias (Valida)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes fuente posibles
variable {r s z t i k x y b : ℕ}

def Clave (s k : ℕ) := ∃ t, previo (P s t) ∧ clave (sello s (P s t))=k

theorem valida (p : Padre s) : Valida (s%9) := by
  simpa only [P,mul_zero,add_zero] using CodexBCincoCopias.clase (dentro p 0)

theorem baja (g : x ≡ y [MOD 3^b]) (l : 12≤b) : clave x=clave y := by
  have a : x%531441=y%531441 := g.of_dvd (Nat.pow_dvd_pow 3 l)
  rw [clave,clave];omega

theorem larga (p : Nudo r s x y) : clave (sello s y)=desde r := by
  exact baja (llegada28 p) (by rw [h];have := (CodexBCincoPuertas.ancho p.1).1;omega)

theorem corta (p : Cita r s 14 x y) : clave (sello s y)=clave (corto r (s%9)) := by
  have g : 10≤peso 14 r := (CodexBIntermedioNecesario.necesario p).1
  have a := baja (llegada14 p) (by rw [tritos];omega)
  simpa only [corto,ajuste,Nat.mod_mod] using a

theorem dentro_de_tabla (p : Padre s) (a : Clave s k) : k∈posibles ∧ senal (s%9) k := by
  obtain ⟨t,⟨d,x,h⟩,rfl⟩ := a
  cases d with
  | una r u =>
    rw [enlace] at h
    have e := (dentro p t).2.symm.trans h.2.1.2
    subst u
    have q := CodexBIntermedioNecesario.necesario h
    rw [corta h]
    exact presente (CodexBRestosDeEntrada.sube h.1.1 q) q (valida h.2.1.1)
  | dos r u =>
    rw [enlace] at h
    have e := (dentro p t).2.symm.trans h.2.1.2
    subst u
    rw [larga h]
    exact incluido h.1.1 _

theorem por28 (p : Padre s) (u : Padre r) : Clave s (desde r) := by
  obtain ⟨_,_,_,_,a⟩ := sale u p
  exact ⟨_,⟨.dos r s,_,a 0⟩,larga (a 0)⟩

theorem por14 (p : Padre s) (u : Padre r) (i : Envia r (s%9)) :
    Clave s (clave (corto r (s%9))) := by
  obtain ⟨_,_,_,_,a⟩ := (CodexBCorteCatorce.correcta u p i).enlace
  exact ⟨_,⟨.una r s,_,a 0⟩,corta (a 0)⟩

theorem ancla (p : Padre s) (u : k∈anclas) : Clave s k := by
  rw [←genera.2,List.mem_map] at u
  obtain ⟨r,j,rfl⟩ := u
  exact por28 p (List.contains_iff_mem.mp (List.all_eq_true.mp genera.1 _ j))

end CodexBProyectaEntradas
#print axioms CodexBProyectaEntradas.dentro_de_tabla
#print axioms CodexBProyectaEntradas.por28
#print axioms CodexBProyectaEntradas.por14
#print axioms CodexBProyectaEntradas.ancla
