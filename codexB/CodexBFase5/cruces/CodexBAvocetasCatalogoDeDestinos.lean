import CodexBAvocetasCuatroVeredictos

/- Codex B · R737 · Avocetas. Si fallan los bloques grandes se puede listar exactamente el peso y el destino de toda excepción. Se calculan dos catálogos completos. -/
namespace CodexBAvocetasCatalogoDeDestinos
open Salidas (iterar T)
open Reinicios (peso alzar)
open CodexBTrazo (Trazo junta)
open CodexBAvocetasFilaDeUves (V)
open CodexBAvocetasUnCandidato (prueba candidato fijo correcto)
open CodexBAvocetasDelBitAlTramo (Acierto equiv bit)
open CodexBAvocetasUnBloqueDecide (pesoMinimo escaso)
open CodexBAvocetasLaParteBaja (Dato)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso

def fila (g M p q w : ℕ) :=
  ((List.range (2^(g+5))).filter fun r=>prueba (g+5) (2^g*18) M p q r (3^w)).map
    fun r=>(w,candidato (g+5) (2^g*18) p q r (3^w))

def catalogo (g M p q : ℕ) :=
  (List.range (pesoMinimo g M)).flatMap (fila g M p q)

variable {g M p q w y j i : ℕ}

theorem entrada (g M p q w y : ℕ) :
    (w,y)∈catalogo g M p q ↔ w<pesoMinimo g M ∧ Dato g M p q w y := by
  have l : 0<g+5 := by omega
  simp only [catalogo,fila,List.mem_flatMap,List.mem_range,List.mem_map,
    List.mem_filter,Prod.mk.injEq,correcto l]
  constructor
  · rintro ⟨k,t,r,⟨_,x,h,a⟩,rfl,rfl⟩
    rw [fijo l h a]
    exact ⟨t,h⟩
  rintro ⟨t,h⟩
  exact ⟨w,t,_,⟨Nat.mod_lt _ (by positivity),y,h,rfl⟩,rfl,fijo l h rfl⟩

theorem criterio (b : bit g M p q=false) (j i : ℕ) :
    Acierto g M p q j i ↔ (peso j (V i),iterar j (V i))∈catalogo g M p q := by
  rw [entrada]
  exact ⟨fun t=>⟨escaso b t,(equiv ..).mp t⟩,fun t=>(equiv ..).mpr t.2⟩

theorem cero : catalogo 0 0 13 11=[(0,1),(0,4),(0,8)] := by decide +kernel

theorem uno : catalogo 0 0 14 37=[(1,53)] := by decide +kernel

end CodexBAvocetasCatalogoDeDestinos
#print axioms CodexBAvocetasCatalogoDeDestinos.entrada
#print axioms CodexBAvocetasCatalogoDeDestinos.criterio
#print axioms CodexBAvocetasCatalogoDeDestinos.cero
#print axioms CodexBAvocetasCatalogoDeDestinos.uno
