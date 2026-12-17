/- La flecha que sigue al primer récord del bloque no aparece en
   las visitas físicas anteriores a la primera marca exterior. -/
import BloqueOculto
namespace FlechaOmitida
open Salidas PrimeraMarca EsperaMarcas MinimosTecho FuenteTerminal TechoTerminal
open BloqueOculto RachaOculta EmparejarTecho EmparejarFuente RegistroCadena
open VentanaFlecha SaltoMinimo
variable {m n k M a j i h x l r u : Nat}

theorem siguiente (p : Fecha (24*n+16) m n i) (q : Vacio n k j) :
    Fecha (24*n+17) m k (i+j) ∧
    ∀ d b, i<d → d<i+j → ¬MarcaEn m d b := by
  obtain ⟨v,f,y⟩ := q
  have w (d : Nat) : iterar d (27*n+20)=T (T (iterar (i+d) m)) := by
    rw [← p.1.2]
    change iterar d (iterar 2 (iterar i m))=iterar 2 (iterar (i+d) m)
    rw [← Salidas.sumar, Nat.add_comm 2, Salidas.sumar d, ← Salidas.sumar i d]
  have o (d b : Nat) (e : i<d) (g : d<i+j) (z : MarcaEn m d b) : False := by
    have s := y (d-i) (by omega) (by omega)
    rw [w,show i+(d-i)=d by omega,z] at s
    omega
  refine ⟨⟨⟨by omega,(w j).symm.trans f⟩,?_⟩,o⟩
  intro d g b e
  rcases Nat.lt_trichotomy d i with h|h|h
  · exact p.2 _ h b ⟨by have := e.1; omega,e.2⟩
  · subst d
    have := p.1.2.symm.trans e.2
    have := e.1
    omega
  exact o d b h g e.2

theorem segundo (z : Minimo M m) (e : Primera M m a) (t : 24*n+17≤M) (b : m<24*n+17)
    (p : Primera (24*n+16) m n) (q : Primera (24*n+17) m k)
    (no : ∀ y, Fuente k y → ¬Pierde (24*n+16) y) :
    ∃ x l y, Extra M m n x ∧ Fuente l x ∧ l<n ∧ Activa M x y ∧ Primera (24*n+16) x k := by
  have g : Minimo (24*n+17) m := ⟨z.1,by omega,fun y h =>
    z.2.2 _ (PersistenciaTecho.ampliar t h)⟩
  obtain ⟨x,v⟩ := agregar g q (Nat.le_refl _) b p
  obtain ⟨x',v'⟩ := agregar z e t b p
  have a₁ := v.1.1
  have a₂ := a₁.2.1
  have a₃ := a₁.1
  have a₄ := v.2.1
  have dif : ¬Primera (24*n+16) x n := by
    intro l
    have := a₁.2.2 _ (misma l p (by omega) a₂ (by have := z.1; omega) (by omega))
    omega
  have r : Primera (24*n+16) x k :=
    (igual (n:=n) rfl dif).mpr ((conserva v.2.2.2.1).mp q)
  obtain ⟨l,f⟩ := corresponde (by omega) (terminal a₁) (by omega)
  have o : l<n := by
    apply Nat.lt_of_not_ge
    intro d
    have h := DetectorTecho.directa f (by omega : 24*n+16<24*l+17)
      (.base (by omega : 0<x) a₂)
    have := DetectorTecho.unicoEvento h r
    subst l
    exact no x f v.1
  have h := NacimientoTecho.antes f
  have s := DetectorTecho.directa f (Nat.lt_succ_self (24*l+16))
    (.base (by omega : 0<x) (by omega))
  obtain ⟨y,w⟩ := agregar a₁ r (by omega : 24*l+17≤24*n+16) (by omega) s
  rw [PrecioMinimo.unico v'.1 v.1] at v'
  exact ⟨x,l,y,v',f,o,⟨l,f,w.1,by omega⟩,r⟩

theorem omitir (z : Minimo M m) (e : Fecha M m a h) (b : m<24*n+17)
    (p : Fecha (24*n+16) m n i) (v : Inicio n u) (q : 8≤r) (g : Racha u r)
    (w : iterar r u%4=0) (t : i+(4+r+2)≤h) :
    ∃ x l y, Extra M m n x ∧ Fuente l x ∧ l<n ∧ Activa M x y ∧
      ∀ d, d<h → ¬MarcaEn m d l := by
  obtain ⟨k,o,h₁,h₂,h₃⟩ := salto v q g w
  obtain ⟨j,s⟩ := siguiente p h₁
  have c : 24*n+17≤M :=
    Nat.le_of_not_lt fun u => e.2 i (by omega) n ⟨u,p.1.2⟩
  have no (y : Nat) (f : Fuente k y) : ¬Pierde (24*n+16) y := by
    rw [FuenteTerminal.unica f h₃]
    exact IntercalarPrecio.previo h₂
  obtain ⟨x,l,y,u₁,f,v₁,u₂,prim⟩ := segundo z ⟨h,e⟩ c b ⟨i,p⟩ ⟨_,j⟩ no
  refine ⟨x,l,y,u₁,f,v₁,u₂,?_⟩
  intro d a₁ m₁
  have s₁ := (entrada f m₁).mpr prim
  obtain ⟨v₂,v₃⟩ := localiza e (by omega : 24*n+16≤M) (n:=n) p.1.2
    (by omega) (k:=k) j.1.2 t (by omega) s₁ a₁
  have : d≠i+(4+r+2) := by
    intro eq
    subst d
    have := Eq.trans (Eq.symm m₁) j.1.2
    have := h₁.1
    omega
  exact s d l v₂ (by omega) m₁

end FlechaOmitida
#print axioms FlechaOmitida.siguiente
#print axioms FlechaOmitida.segundo
#print axioms FlechaOmitida.omitir
