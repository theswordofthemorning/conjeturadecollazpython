import CodexBAvocetasLosCuatroTerminosVisibles

/- Codex B · R1061 · Avocetas. La cota de sumas controla el producto de las dos escalas si los saltos difieren en al menos dos. En los casos vecinos basta comparar cada escala con su componente impar. -/
namespace CodexBAvocetasCuandoSeSeparanLosRelojes
open CodexBAvocetasElDeterminantePequeno (det)
variable {X Y Z U D C P A L B V : ℤ} {a b m n p q r s : ℕ}
open CodexBAvocetasElTerminoQueSobrevive (Unidad Visible Sumas Nivel termino cubre primero)
open CodexBAvocetasLasDosVisitasAlCorte (Reparto)
open CodexBAvocetasLosCuatroTerminosVisibles (inicial todos maximo)

def dte (p q r s n m a b : ℕ) := det (3^a) (2^n) (3^b) (2^m) p q r s
def prod (n m a b : ℕ) : ℤ := (3^a+2^n)*(3^b+2^m)
def Cota (C P D : ℤ) := ∃ M : ℤ, 0≤M ∧ P≤625*M ∧ M^31≤C*|D|^32

theorem pieza (h : p≤3) (l : q≤3) (g : p≠q)
    (e : X=((p:ℤ)-q)*2^m*3^n) : Unidad X ∧ Nivel X m ∧ 2^m*3^n≤|X| := by
  apply termino e
  · have := le_abs_self ((p:ℤ)-q)
    have := neg_le_abs ((p:ℤ)-q)
    omega
  rw [abs_le]
  omega

theorem cuatro (h : Reparto p q r s) (l : 2≤m) (o : m≤n) (f : Sumas C)
    (c : n≤m+1 → prod n m a b≤625*3^(a+b)) :
    Cota C (prod n m a b) (dte p q r s n m a b) := by
  let x : ℤ := (p-(r:ℤ))*3^a*3^b
  let y : ℤ := (s-(p:ℤ))*3^a*2^m
  let z : ℤ := (r-(q:ℤ))*2^n*3^b
  let u : ℤ := (q-(s:ℤ))*2^n*2^m
  have e : dte p q r s n m a b=x+y+z+u := rfl
  obtain ⟨ap,aq,ar,as',_,pr,ps,qr,qs,_⟩ := h
  obtain ⟨x1,x2,x3⟩ := pieza (X:=x) (m:=0) (n:=a+b) ap ar pr (by unfold x;rw [pow_add];ring)
  obtain ⟨y1,y2,y3⟩ := pieza (X:=y) (m:=m) (n:=a) as' ap ps.symm (by unfold y;ring)
  obtain ⟨z1,z2,z3⟩ := pieza (X:=z) (m:=n) (n:=b) ar aq qr.symm rfl
  obtain ⟨u1,u2,u3⟩ := pieza (X:=u) (m:=n+m) (n:=0) aq as' qs (by unfold u;rw [pow_add];ring)
  rw [pow_zero,one_mul] at x3
  by_cases t : n≤m+1
  · refine ⟨|x|,abs_nonneg _,(c t).trans (by omega),?_⟩
    rw [e]
    exact f.2 _ _ _ _ x1 y1 z1 u1 (inicial x2 y2 z2 u2 l o)
  have h := todos x2 y2 z2 u2 l (by omega)
  obtain ⟨g,v,bnd⟩ := maximo x1 y1 z1 u1 h f e
  refine ⟨_,v,?_,g⟩
  have k : prod n m a b=3^(a+b)+2^m*3^a+2^n*3^b+2^(n+m)*3^0 := by
    unfold prod
    rw [pow_add,pow_add]
    ring
  rw [k]
  omega

end CodexBAvocetasCuandoSeSeparanLosRelojes
#print axioms CodexBAvocetasCuandoSeSeparanLosRelojes.pieza
#print axioms CodexBAvocetasCuandoSeSeparanLosRelojes.cuatro
