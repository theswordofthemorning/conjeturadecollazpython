/- En el grafo sin límite de índices ni de fechas, un retorno a la
   fuente desde su rama D equivale a la presencia de un ciclo no trivial. -/
import CierreComponente
namespace RetornoFuente
open Salidas Copa VecinasPrefijo TerminalesHuella FuenteTerminal TrasladoBajadas
open ParesRelativos CaminoTerminal SumideroTerminal
variable {x s t b n i j : Nat} {f : Nat → Nat}

inductive Acceso (x : Nat) : Nat → Prop where
  | inicio {s : Nat} : Hoja x s → Acceso x s
  | mas {s t n : Nat} : Acceso x s → Fuente n s → Hoja (18*n+13) t → Acceso x t

theorem hojas (g : 0<x) (i : Nat) : ∀ t, Hoja (iterar i x) t → Acceso x t := by
  induction i with
  | zero => exact fun _ w => .inicio w
  | succ i ih =>
    rw [sumar i 1]
    intro t h
    change Hoja (T (iterar i x)) t at h
    by_cases v : Hoja (iterar i x) t
    · exact ih _ v
    obtain ⟨k,r⟩ := SalidaTerminal.existe (positivo g i) ⟨t,h,v⟩
    obtain ⟨a,b⟩ := hay (a:=16*k+11) (by omega)
    exact .mas (ih _ ((SalidaTerminal.forma r).1 _ b)) b
      ((((SalidaTerminal.forma r).2 _).mp h).resolve_left v)

theorem exacto (g : 0<x) : Acceso x t ↔ Alcanza x t ∧ Terminal t := by
  constructor
  · intro h
    induction h with
    | inicio p => exact ⟨⟨0,p.1⟩,p.2⟩
    | mas _ o p ih => exact ⟨trans g ih.1 (ProlongacionTotal.rama o p),p.2⟩
  rintro ⟨⟨i,u⟩,r⟩
  exact hojas g i _ ⟨u,r⟩

theorem estricto (p : Fuente n s) (q : Acceso (18*n+13) t) :
    Ventaja s t 1 ∧ (Llega s → Llega t ∧ ParesTerminales.E t<ParesTerminales.E s) := by
  induction q with
  | inicio u => exact ⟨flecha p u,fun h => ParesTerminales.disminuye h p u⟩
  | mas _ g v ih =>
    have w := componer ih.1 (flecha g v)
    obtain ⟨i,j,z,l⟩ := w
    refine ⟨⟨i,j,z,by omega⟩,?_⟩
    intro h
    obtain ⟨q,d⟩ := ih.2 h
    obtain ⟨u,r⟩ := ParesTerminales.disminuye q g v
    exact ⟨u,by omega⟩

def Ciclica (x : Nat) := Repite x ∧ ¬Llega x

theorem suficiente (p : Fuente n s) (q : Alcanza (18*n+13) s) : Ciclica s := by
  have r := (exacto (by omega : 0<18*n+13)).mpr ⟨q,p.2⟩
  obtain ⟨v,h⟩ := estricto p r
  exact ⟨propia v (by omega),fun l => Nat.lt_irrefl _ (h l).2⟩

theorem regreso (p : Traza x f) (q : ¬Llega x) (g : i<j) (r : f i=f j) :
    ∃ n, Fuente n (f i) ∧ Alcanza (18*n+13) (f i) := by
  rcases p.2 i with ⟨u,_⟩|⟨n,a,b⟩
  · exact False.elim (q ((llegada p).mpr ⟨_,u⟩))
  have h : ∀ d, Alcanza (18*n+13) (f (i+1+d)) := by
    intro d
    induction d with
    | zero => exact ⟨0,b.1⟩
    | succ d ih => exact trans (by omega) ih (alcance (p.2 (i+1+d)))
  have v := h (j-(i+1))
  rw [show i+1+(j-(i+1))=j by omega,← r] at v
  exact ⟨n,a,v⟩

theorem necesaria (g : 0<x) (c : Ciclica x) :
    ∃ n s, Fuente n s ∧ Alcanza x s ∧ Alcanza (18*n+13) s := by
  have p := existe selector g
  obtain ⟨i,j,r,e⟩ := (coincide g p).mp c.1
  obtain ⟨n,o,h⟩ := regreso p c.2 r e
  exact ⟨n,_,o,desde g p i,h⟩

theorem criterio : (∃ x, 0<x ∧ Ciclica x) ↔
    ∃ n s, Fuente n s ∧ Alcanza (18*n+13) s := by
  constructor
  · rintro ⟨x,g,c⟩
    obtain ⟨n,s,p,_,h⟩ := necesaria g c
    exact ⟨n,s,p,h⟩
  rintro ⟨n,s,p,h⟩
  exact ⟨s,by have := (valor p).2; omega,suficiente p h⟩

end RetornoFuente
#print axioms RetornoFuente.exacto
#print axioms RetornoFuente.suficiente
#print axioms RetornoFuente.necesaria
#print axioms RetornoFuente.criterio
