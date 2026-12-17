/- Un solo prefijo busca el código distinguido de cada hoja de su lista.
   Se conserva el propio origen durante la búsqueda. -/
import PlazoUno
namespace PrimerCodigo
open Salidas Copa VecinasPrefijo TerminalesHuella IndiceTerminal
open InduccionImpares PesoFlechas PesoPrefijo ListaTerminales RedHuellas

def BajaPropia (v H : Nat) :=
  ∃ s l, Hojas H (origen v) s ∧ Indice s l ∧ codigo l<v

variable {v H L s l : Nat}

theorem asociado (p : Indice s l) :
    I (origen (codigo l)) 0=(s,if s=3*l then 1 else 0) := by
  rw [InduccionImpares.valor,ir (a:=9*l+2) (b:=6*l+1) (by omega) (by omega)]
  obtain ⟨g,t,rfl|rfl⟩ := p
  · obtain ⟨F,f,_⟩ := VecinasPrefijo.existe (3*l)
    have h := (IndiceTerminal.primero f (by omega)).mp t
    have b : Baja (6*l+1) ((6*l+1)/2) :=
      Or.inr (Or.inr (Or.inr ⟨by omega,by omega,rfl,3*F,triple f,by omega⟩))
    rw [im (by omega) (by omega) (by omega) b,show (6*l+1)/2=3*l by omega,if_pos rfl]
    exact (fin g t 1).1
  rw [if_neg (by omega : 6*l+1≠3*l)]
  exact (fin g t 0).1

theorem propio (e : Elegido v) :
    ∃ s l, Indice s l ∧ codigo l=v ∧ PrioridadR.inicial (origen v)=s := by
  obtain ⟨l,k,rfl⟩ := (clasificacion v).mp e
  have h : ∃ s, Indice s l := by
    rcases k with rfl|c
    · exact ⟨1,by decide,fun b h => by unfold Baja at h; omega,Or.inr rfl⟩
    obtain ⟨s,_,q⟩ := (dominio l).mpr c
    exact ⟨s,q⟩
  obtain ⟨s,p⟩ := h
  exact ⟨s,l,p,rfl,congrArg Prod.fst (asociado p)⟩

theorem tiempo : BajaPropia v H ↔ ∃ s l i, Indice s l ∧ codigo l<v ∧
    Avance libre (inicio (origen v)) (s,i) ∧
    i≤pares (origen v) H+B (iterar H (origen v)) := by
  have g : 0<origen v := by unfold origen; split <;> omega
  constructor
  · rintro ⟨s,l,w,p,h⟩
    obtain ⟨i,t,u⟩ := (ListaTerminales.hojas g).mp w
    exact ⟨s,l,i,p,h,t,u⟩
  rintro ⟨s,l,i,p,h,t,u⟩
  exact ⟨s,l,(ListaTerminales.hojas g).mpr ⟨i,t,u⟩,p,h⟩

theorem menor (g : v/2<L) (r : BajaPropia v H) : Menor v L H := by
  obtain ⟨s,l,w,p,h⟩ := r
  have c : l=0 ∨ Clases l := by
    by_cases k : s=1
    · have := p.2.2
      omega
    exact Or.inr ((dominio l).mp ⟨s,by have := p.1; omega,p⟩)
  have b : Hojas H (origen (codigo l)) s := by
    rw [InduccionImpares.valor]
    exact ⟨0,Nat.zero_le _,IndiceTerminal.contiene p⟩
  obtain ⟨_,t,f⟩ := EncuentroFlechas.cabe g
  obtain ⟨_,y,a⟩ := EncuentroFlechas.cabe (v:=codigo l) (L:=L) (by omega)
  exact ⟨_,h,(clasificacion _).mpr ⟨l,c,rfl⟩,.unir (.hoja t f w) (.vuelta (.hoja y a b))⟩

theorem criterio : (∀ x, 0<x → Llega x) ↔
    ∀ v, 0<v → Elegido v → ∃ H, BajaPropia v H := by
  constructor
  · intro p v h _
    obtain ⟨i,q⟩ := p (origen v) (by unfold origen; split <;> omega)
    have t : Terminal 1 := fun b y => by unfold Baja at y; omega
    have w : Hoja (iterar i (origen v)) 1 := by rw [q]; exact ⟨mismo _,t⟩
    exact ⟨i,1,0,⟨i,Nat.le_refl _,w⟩,⟨by decide,t,Or.inr rfl⟩,h⟩
  intro p
  rw [InduccionImpares.todos]
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro e
    by_cases k : v=0
    · subst v; exact ⟨1,rfl⟩
    obtain ⟨_,t⟩ := p v (by omega) e
    obtain ⟨u,d,k,r⟩ := menor (L:=v+1) (by omega) t
    exact (mismo_fin (reunion r)).mpr (ih u d k)

theorem novedad {i x : Nat} (w : Hojas (i+1) x s) (h : ¬Hojas i x s) :
    iterar i x < iterar (i+1) x := by
  obtain ⟨j,g,l⟩ := w
  have a : j=i+1 := by
    by_cases b : j≤i
    · exact (h ⟨j,b,l⟩).elim
    omega
  subst j
  rw [sumar i 1] at l ⊢
  change iterar i x<T (iterar i x)
  by_cases p : iterar i x%2=0
  · have b : Baja (iterar i x) (iterar 1 (iterar i x)) := by
      change Baja _ (T _)
      exact Or.inl ⟨p,by unfold T; rw [if_pos p]⟩
    exact (h ⟨i,Nat.le_refl _,FechasTerminales.paso b l⟩).elim
  unfold T
  rw [if_neg p]
  omega

theorem sinEmpate {i : Nat} (w : BajaPropia v (i+1)) (h : ¬BajaPropia v i)
    (p : origen v≤iterar i (origen v)) : origen v<iterar (i+1) (origen v) := by
  obtain ⟨s,l,k,t,f⟩ := w
  exact Nat.lt_of_le_of_lt p (novedad k (fun d => h ⟨s,l,d,t,f⟩))

end PrimerCodigo
#print axioms PrimerCodigo.asociado
#print axioms PrimerCodigo.tiempo
#print axioms PrimerCodigo.menor
#print axioms PrimerCodigo.criterio
#print axioms PrimerCodigo.sinEmpate
