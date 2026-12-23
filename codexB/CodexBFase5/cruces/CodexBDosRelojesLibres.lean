import CodexBModeloDelReloj

/- Codex B · A diferencia del orden físico, un rival que vence por
   precio puede partir más arriba. Si se adelanta al orden físico
   camina por encima del origen en todos los pasos anteriores.
   La misma marca identifica al viajero en ambos fallos. -/
namespace CodexBDosRelojesLibres
open Salidas (iterar sumar)
open CodexBRelojSinCota CodexBMarcaDelVisitante CodexBModeloDelReloj
open CodexBPrecioTecho (Pierde)
open scoped Classical
attribute [local irreducible] Salidas.T iterar Reinicios.peso
variable {x y R d j K q n : ℕ}

def acierta (K x : ℕ) :=
  iterar K x<x ∧ vista x=modelo K x ∧ Pierde x=modelo K x

theorem falla_precio (c : iterar K x<x) (e : vista x=modelo K x)
    (f : ¬acierta K x) :
    ∃ j≤K, Pierde x j ∧ ¬vista x j := by
  have p : 0<x := by omega
  by_contra! v
  apply f
  refine ⟨c,e,?_⟩
  funext j
  apply propext
  refine ⟨fun b=>?_,precio p⟩
  rw [←e]
  rcases le_total j K with a|a
  · exact v j a b
  exact sufijo (verdadera (fin p c)) a

theorem largo (h : 6^K<x) (l : j≤K) (u : Pierde x j) (v : ¬vista x j) :
    ∃ y d, 0<y ∧ y<x+2^K ∧ K<d ∧ iterar d y=iterar j x ∧
      ∀ i, 0 < i → i≤d → x ≤ iterar i y := by
  obtain ⟨y,d,c,e,s⟩ := u
  have b : K<d := by
    by_contra! b
    have a := (fija (show 0<x from Nat.zero_lt_of_lt h) l).mpr ⟨y,d,c,b,e,s⟩
    rw [←segunda h] at a
    exact v (una_direccion a)
  have a := CodexBTrasladaCita.inicial e (by unfold CodexBPrecioTecho.Mejora at s;omega)
  refine ⟨y,d,c,a.trans_le (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) l) _),
    b,e,?_⟩
  intro i _ g
  by_contra! r
  exact v ⟨_,BasesPadres.positivo _ _ c,r,d-i,by rw [←sumar,Nat.add_sub_of_le g];exact e⟩

theorem asigna (a : 6^K<R) (b : R≤x) (h : 0<K) (l : iterar K x<R)
    (f : ¬acierta K x) :
    ∃ y q, 0<y ∧ y<x+2^K ∧ R ≤ iterar K y ∧ q≤K ∧ marca R K x y q := by
  have z := a.trans_le b
  have r : 0<R := by omega
  by_cases e : vista x=modelo K x
  · obtain ⟨j,p,u,v⟩ := falla_precio (l.trans_le b) e f
    obtain ⟨y,d,c,g,m,t,w⟩ := largo z p u v
    have k : ∃ q, iterar (d+q) y<R :=
      ⟨K-j,by rw [sumar,t,←sumar,Nat.add_sub_of_le p];exact l⟩
    let q := Nat.find k
    have hq : q≤K-j := Nat.find_min' k (by rw [sumar,t,←sumar,Nat.add_sub_of_le p];exact l)
    refine ⟨y,q,c,g,b.trans (w K h m.le),by omega,r.trans_le b,j,p,
      fun s=>v (verdadera s),d,t.symm,by omega,Nat.find_spec k,?_⟩
    intro i hi hi'
    rcases le_or_gt i d with t'|t'
    · exact b.trans (w i hi t')
    have g' := Nat.find_min k (show i-d<q by omega)
    rwa [Nat.add_sub_of_le t'.le,not_lt] at g'
  have m : fallo K x := by rwa [fallo,segunda z]
  obtain ⟨y,q,c,g,w⟩ := CodexBMarcaDelVisitante.asigna r b h l m
  exact ⟨y,q,c,g.trans_le (Nat.le_add_right _ _),w⟩

end CodexBDosRelojesLibres

#print axioms CodexBDosRelojesLibres.falla_precio
#print axioms CodexBDosRelojesLibres.largo
#print axioms CodexBDosRelojesLibres.asigna
