import CodexBRecordPrecio

/- Codex B · La última subida impar a una raíz par se proyecta
   sobre la última subida impar de la raíz del centro. -/
namespace CodexBCimaProyectada
open Filter Salidas Reinicios CodexBEntorno CodexBCima CodexBEntrada CodexBRecorrido
open CodexBFila CodexBProyectar CodexBArbolCima CodexBFlechaAfin CodexBPrimerExceso
open CodexBCopia CodexBOrdenLocal CodexBLimiteL CodexBCadenas
variable {x y b X Y p H A a e j : ℕ}

theorem pie (s : Zona b X) (l : X≤b) (v : (b+1)%2=0) :
    ∃ Y, Admite Y ∧ cima Y=b+1 := by
  obtain ⟨i,h,g⟩ := CodexBEnlaceFG.punto l s
  have w := g i le_rfl
  have a : iterar i X%2=1 := by unfold T at h;split at h <;> omega
  obtain ⟨Y,q,r⟩ := CodexBCima.pie (h ▸ (crece a).2 : (b+1)%3=2)
  exact ⟨Y,q,fin_unico (correcta Y).1 r (correcta Y).2 v⟩

theorem raiz (g : Datos b p H A) : Punto b p H A (b+1) p (3^H*A) := by
  have s : Llega b 0 (b+1) := ⟨rfl,by simp⟩
  simpa only [CodexBTraslado.paso,peso,pow_zero,one_mul,Nat.sub_zero] using
    posicion g s (show iterar 0 p=p from rfl)
      (by simpa [CodexBTraslado.paso,peso] using g.cima)

theorem cima_centro (g : Datos b p H A) (h : Punto b p H A Y y e)
    (l : cima Y=b+1) : cima y=p := by
  have u := raiz g
  apply (CodexBCimaAfin.cima_afin y).unico
  refine ⟨_,_,h.suave,u.suave,h.enlace u,?_⟩
  rintro (_|t) z
  · omega
  obtain ⟨f,r,w⟩ := copiar g t
  rw [←h.formula w,←u.formula w]
  obtain ⟨s,k⟩ := correcta Y
  rw [l] at s k
  obtain ⟨m,a⟩ := r.subida h.zona k s
  exact fin_unico (correcta _).1 a (correcta _).2 ((r.dos m).trans k)

theorem hasta_pie (g : Datos b p H A) (h : Punto b p H A X x a)
    (r : Lider b (b+1) X) (v : (b+1)%2=0) :
    ∃ y, Admite y ∧ cima y=p ∧ ∃ i, limite^[i] x=y := by
  obtain ⟨Y,q,f⟩ := pie h.zona r.2.1 v
  obtain ⟨y,e,m⟩ := proyecta g (mismo_techo q f).1
  obtain ⟨i,n,l⟩ := lider_hasta r q f
  have w := CodexBPrimerExceso.admisible (show Activo b X from ⟨_,r⟩)
  exact ⟨y,m.admite.mp q,cima_centro g m f,i,lleva g m h w n l⟩

end CodexBCimaProyectada

#print axioms CodexBCimaProyectada.cima_centro
#print axioms CodexBCimaProyectada.hasta_pie
