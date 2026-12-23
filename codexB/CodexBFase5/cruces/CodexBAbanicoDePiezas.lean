import CodexBPesoFormal

/- Codex B · Para una etiqueta inicial elegimos los destinos
   válidos de la primera pieza de 14 o de 28 indivisible. -/
namespace CodexBAbanicoDePiezas
open Salidas (iterar T)
open Reinicios (peso)
open CodexBArranque CodexBTextoDeUves CodexBInventarioDePesos
open CodexBCuentaCatorce (emite)
open CodexBCorteCatorce (Envia)
open CodexBLecturaUnica (entera)
open CodexBCincoCopias (Valida)
open CodexBDoceIntermedios (columna)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes padres extra
variable {r s t u i j : ℕ}

def cortas (r : ℕ) := if tipo r=8 then [] else padres (tipo r)
def resto := padres 1 ++ padres 3 ++ padres 7
def largas (r : ℕ) := padres 0 ++ padres 6 ++ if tipo r=8 then resto else []

theorem marca (r : ℕ) : tipo r=8 ↔ ¬emite r := by
  rw [tipo,salida];split_ifs <;> simp_all only [iff_false,not_true_eq_false,
    not_false_eq_true] <;> omega

theorem recibe (p : Padre r) : s∈cortas r ↔ Padre s ∧ Envia r (s%9) := by
  rw [cortas]
  constructor
  · split
    · simp
    rename_i e
    have h := not_not.mp (mt (marca r).mpr e)
    obtain ⟨a,c,b⟩ := CodexBCuentaCatorce.clase.mp h
    rw [clase,tipo,ite_eq_left h,salida_de c b]
    exact fun ⟨q,f⟩=>⟨q,by rwa [f]⟩
  rintro ⟨q,w⟩
  have e : emite r := by
    have f := CodexBRestosDeEntrada.sube p w
    rw [CodexBCuentaCatorce.fuente,List.mem_filter,decide_eq_true_eq] at f
    exact f.2
  have i : s%9≠6 := fun h=>(CodexBCuentaCatorce.datos p).1 (by rwa [h] at w)
  have j : CodexBDoceIntermedios.fila (s%9) := by
    have v := CodexBProyectaEntradas.valida q
    unfold Valida at v
    unfold CodexBDoceIntermedios.fila;omega
  rw [ite_eq_right (mt (marca r).mp (not_not.mpr e)),clase,tipo,ite_eq_left e,salida_de j w]
  exact ⟨q,rfl⟩

theorem segunda : s∈largas r ↔ Padre s ∧ entera (.dos r s) := by
  by_cases h : emite r
  · rw [largas,ite_eq_right (mt (marca r).mp (not_not.mpr h)),List.append_nil,
      List.mem_append,clase,clase,entera,columna]
    constructor
    · rintro (⟨q,i⟩|⟨q,i⟩) <;> exact ⟨q,fun g=>by have := g.2;omega⟩
    rintro ⟨q,v⟩
    have i := CodexBProyectaEntradas.valida q
    unfold Valida at i
    have j : ¬(s%9=1 ∨ s%9=3 ∨ s%9=7) := fun x=>v ⟨h,x⟩
    rcases (show s%9=0 ∨ s%9=6 by omega) with i|i
    · exact .inl ⟨q,i⟩
    exact .inr ⟨q,i⟩
  rw [largas,ite_eq_left ((marca r).mpr h),resto,entera]
  simp only [List.mem_append,clase,h,false_and,not_false_eq_true,and_true]
  constructor
  · tauto
  intro q
  have v := CodexBProyectaEntradas.valida q
  unfold Valida at v
  tauto

theorem unicas14 (r : ℕ) : (cortas r).Nodup := by
  rw [cortas];split
  · exact List.nodup_nil
  exact distintos _

theorem unicas28 (r : ℕ) : (largas r).Nodup := by
  have k (i j : ℕ) (v : i≠j) : ∀ a∈padres i, ∀ b∈padres j, a≠b := by
    rintro a p b q rfl
    exact v ((clase.mp p).2.symm.trans (clase.mp q).2)
  rw [largas,resto]
  split
  · simp only [List.nodup_append,distintos,List.mem_append,true_and]
    refine ⟨k _ _ (by decide),⟨k _ _ (by decide),?_⟩,?_⟩
    · rintro a (p|p) b q
      · exact k _ _ (by decide) _ p _ q
      exact k _ _ (by decide) _ p _ q
    rintro a (p|p) b ((q|q)|q) <;> exact k _ _ (by decide) _ p _ q
  rw [List.append_nil,List.nodup_append]
  exact ⟨distintos _,distintos _,k _ _ (by decide)⟩

end CodexBAbanicoDePiezas
#print axioms CodexBAbanicoDePiezas.recibe
#print axioms CodexBAbanicoDePiezas.segunda
#print axioms CodexBAbanicoDePiezas.unicas14
#print axioms CodexBAbanicoDePiezas.unicas28
